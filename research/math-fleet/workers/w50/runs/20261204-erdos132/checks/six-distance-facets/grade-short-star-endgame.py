"""Check the short final four-star contradiction and its Euclidean and canonical prerequisites."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import zipfile

project, work, output = (Path(p).resolve() for p in sys.argv[1:4])
packet = Path(__file__).resolve().parent
work.mkdir(parents=True, exist_ok=True)
output.mkdir(parents=True, exist_ok=True)

def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()

def load(name):
    parent = packet.parents[1]/"finite" if name=="ReflectedGramSoundness" else packet
    oid = git(parent, "rev-parse", "HEAD:./"+name+".lean")
    raw = subprocess.check_output(["git", "-C", str(parent), "cat-file", "blob", oid])
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == oid
    return oid, raw

def digest(raw):
    return sha256(raw).hexdigest()

formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib = "0df444a360eaa60ab8c11dca51a86af692955474"
lean = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean
assert git(project, "rev-parse", "HEAD") == formal
assert git(project/".lake/packages/mathlib", "rev-parse", "HEAD") == mathlib
packages = sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",*packages])))
archive = Path(sys.argv[4]).resolve()
assert digest(archive.read_bytes()) == "8ec9cbf77cdc1c4e838384c8a7203f42f58b0a835be74d25058551555c66b4c2"
expected_cache = {
    "OMAStatements/S_erdos_132":"dbd51d6176978b2a6a89be618e5deb0843295f57",
    "CollinearRare":"3920f61b39b145931c9e76db3d8e2dde0219bb7c",
    "FrequencyBudget":"f058e82d8c5601ea009ea224acd46926295739e0",
    "OddRareMass":"bdb611273bb2ef9154a5024b44f8da9b807dc7c2",
    "ScarceColourCover":"cdc05dce471ea55cefafaf82597f6b61483fed73",
    "OddScarceCore":"ee37407ba013246eb137e4778842a049386c2e82",
    "ThirteenFrequency":"43822f2007a50882ffe4b6d5e3d3ea240adffa3f",
}
with zipfile.ZipFile(archive) as z:
    def one(suffix):
        names=[n for n in z.namelist() if ("/"+n).endswith("/"+suffix)]
        assert len(names)==1,(suffix,names)
        return z.read(names[0])
    grades=json.loads(one("physical-modules.json"))
    prior=json.loads(one("physical-result.json"))
    assert prior["git_commit"]=="352c7ab29f7528e93b24c9fb9f12cf20c0a1cd0b" and prior["exit_status"]==0
    for module,oid in expected_cache.items():
        name=module.split("/")[-1]
        prefix="canonical-object/" if "/" in module else "checked-dependencies/"
        src=one(prefix+name+".lean")
        assert sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()==oid
        assert digest(src)==grades[module]["source_sha256"] and grades[module]["exit_status"]==0
        assert digest(one(prefix+name+".olean"))==grades[module]["object_sha256"]
        folder = work/Path(module).parent
        folder.mkdir(parents=True,exist_ok=True)
        for path in z.namelist():
            filename=Path(path).name
            if ("/"+path).endswith("/"+prefix+filename) and filename.startswith(name+"."):
                (folder/filename).write_bytes(z.read(path))
gram_archive=Path(sys.argv[5]).resolve()
assert digest(gram_archive.read_bytes())=="8616f56d3f7e1f376707099c0256354cee82beecb0d875a6f439271a1795bcf3"
restored={}
with zipfile.ZipFile(gram_archive) as z:
    def take(suffix):
        names=[n for n in z.namelist() if ("/"+n).endswith("/"+suffix)]
        assert len(names)==1,(suffix,names)
        return z.read(names[0])
    producer=json.loads(take("grade-run.json"))
    assert producer["run"]=="48019401431" and producer["harness"]=="f41958c82e5714ff0c03ebd3baa1ad864f3adb1b"
    previous=json.loads(take("receipt.json"))
    assert previous["lean"]==lean
    sources=json.loads(take("source-audit.json"))["sources"]
    def restore(name):
        if name in restored:return
        row=sources[name]
        for dep in row["imports"]:restore(dep)
        status=previous["modules"][name]
        assert status["accepted"] and status["source_sha256"]==row["sha256"]
        stem="/".join(name.split("."))
        source=take("build/"+stem+".lean")
        assert digest(source)==row["sha256"] and sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()==row["source_blob"]
        obj=take("build/"+stem+".olean")
        assert digest(obj)==status["olean_sha256"]
        for suffix in (".lean",".olean",".olean.private",".olean.server",".ir",".ir.sig",".ilean"):
            key="build/"+stem+suffix
            entries=[v for v in z.namelist() if ("/"+v).endswith("/"+key)]
            if len(entries)==1:
                dest=work/(stem+suffix)
                dest.parent.mkdir(exist_ok=True,parents=True)
                dest.write_bytes(z.read(entries[0]))
        restored[name]=dict(row,olean_sha256=status["olean_sha256"])
    for dep in sources["ReflectedGramSoundness"]["imports"]:restore(dep)
assert {"MixedGram","PatternSoundness","ReflectedSparseCore","ReflectedGramCore","ReflectedSparseSoundness"}<=set(restored)
dependencies = {
    "DistinctAnchorStars":[],
    "OrderedEdgeWitnesses":[],
    "PackedSubword":[],
    "SevenAnchorPairs":[],
    "ShortStarCover":["PackedSubword","SevenAnchorPairs"],
    "ShortStarCoverData":["ShortStarCover"],
    "ReflectedGramSoundness":[],
    "ReflectedSubwordSoundness":["PackedSubword","ReflectedGramSoundness"],
    "ShortStarPhysical":["ShortStarCoverData","ReflectedSubwordSoundness"],
}
record = {"lean":lean,"formal":formal,"mathlib":mathlib,"worker_commit":git(packet,"rev-parse","HEAD"),"cached_artifact":16156851590,"cached_sources":expected_cache,"modules":{}}
record["gram_artifact"]=16165510565
record["gram_sources"]=restored
verified = set()
for name, imports in dependencies.items():
    oid, source = load(name)
    item = {"git_blob":oid,"source_sha256":digest(source)}
    record["modules"][name] = item
    skipped = set(imports)-verified
    if skipped:
        item["blocked_by"] = sorted(skipped)
    else:
        (work/(name+".lean")).write_bytes(source)
        command = ["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
        print("+", *command, flush=True)
        proc = subprocess.run(command,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (output/(name+".log")).write_bytes(proc.stdout)
        log = proc.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
        print(log,flush=True)
        print("EXIT",proc.returncode,name,flush=True)
        item.update(command=command,exit_status=proc.returncode,stdout_sha256=digest(proc.stdout))
        if proc.returncode == 0:
            matches = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
            audits = {decl:[x.strip() for x in axes.split(",") if x.strip()] for decl,axes in matches}
            requested = {line.split()[2] for line in source.decode().splitlines() if line.startswith("#print axioms ")}
            assert requested <= set(audits)
            assert all(set(axes)<={"propext","Classical.choice","Quot.sound"} for axes in audits.values())
            assert not re.search(r"\b(sorryAx|native_decide|admit|sorry)\b",log)
            item.update(axioms=audits,object_sha256=digest((work/(name+".olean")).read_bytes()),
                        warnings=[line for line in log.splitlines() if "warning:" in line])
            folder=output/"verified"
            folder.mkdir(exist_ok=True)
            for file in work.glob(name+".*"):
                if file.is_file():
                    shutil.copyfile(file,folder/file.name)
            if not item["warnings"]:
                verified.add(name)
    (output/"receipt.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
assert verified == set(dependencies), sorted(set(dependencies)-verified)

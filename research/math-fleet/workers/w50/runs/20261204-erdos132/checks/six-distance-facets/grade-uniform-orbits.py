"""Grade the three uniform small distance words and their physical root-of-unity orbits."""
import json, os, re, shutil, subprocess, sys
from hashlib import sha1, sha256
from pathlib import Path

project, work, output = [Path(s).resolve() for s in sys.argv[1:]]
packet=Path(__file__).resolve().parent
finite=packet.parents[1]/"finite"
work.mkdir(parents=True,exist_ok=True)
output.mkdir(parents=True,exist_ok=True)
def git(p,*args):
    return subprocess.check_output(["git","-C",str(p),*args],text=True).strip()
def blob(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def digest(raw):
    return sha256(raw).hexdigest()
formal="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib="0df444a360eaa60ab8c11dca51a86af692955474"
assert git(project,"rev-parse","HEAD")==formal
assert git(project/".lake/packages/mathlib","rev-parse","HEAD")==mathlib
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
allow={"propext","Quot.sound","Classical.choice"}
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",
    *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])))
orig={
    "SixColourWords":(packet,"62de72515a5fee71d15c97d18b82cf06be9b14d4"),
    "ElevenTemplateBudget":(finite,"60a238582afafe079d1e5d8bec1f877a00213e28"),
    "ElevenAssignments":(finite,"05d7ba50da1cb538bd1fffc26ab2d9e7f2230d58"),
    "ElevenWordExtension":(finite,"99db6cd0435ad3f1f90af55d4f7c2fd1daf3fee2"),
    "ElevenCappedDeck":(finite,"98f1190fff9a2bd889b71abf88780c4efa4b657b"),
    "CircleChordProgressions":(finite,"b4761aaab8e7ed116eb4a8cc7660d05efdb3813c"),
}
ds={
    "SixColourWords":[],
    "CircleChordProgressions":[],
    "WalkDisplacement":[],
    "PuncturedWalkSteps":["CircleChordProgressions"],
    "PuncturedTwelveOrbit":["PuncturedWalkSteps","WalkDisplacement"],
    "PuncturedWordGeometry":["PuncturedTwelveOrbit","SixColourWords"],
    "OddClosedWalk":["PuncturedWalkSteps","WalkDisplacement"],
    "OddClosedSites":["OddClosedWalk"],
    "CyclicSmallWords":["OddClosedSites","SixColourWords"],
    "ElevenRimWord":["CyclicSmallWords"],
    "ElevenTemplateBudget":[],
    "ElevenAssignments":["ElevenTemplateBudget"],
    "ElevenWordExtension":["ElevenAssignments"],
    "ElevenCappedDeck":["ElevenWordExtension"],
    "ExactCappedWord":["ElevenCappedDeck"],
}
record={"lean":version,"mathlib":mathlib,"formal":formal,"worker_head":git(packet,"rev-parse","HEAD"),"modules":{}}
okay=set()
for name,deps in ds.items():
    directory,pin=orig.get(name,(packet,None))
    src=directory/(name+".lean")
    expected=git(directory,"rev-parse","HEAD:./"+src.name)
    raw=subprocess.check_output(["git","-C",str(directory),"cat-file","blob",expected])
    assert blob(raw)==expected and (pin is None or pin==expected)
    target=work/src.name
    target.write_bytes(raw)
    rec={"source_git_blob":expected,"source_sha256":digest(raw),"direct_local_dependencies":deps}
    record["modules"][name]=rec
    missing=set(deps)-okay
    if missing:
        rec["blocked_by"]=sorted(missing)
        print("BLOCKED",name,sorted(missing),flush=True)
    else:
        cmd=["lean","-j1","-s","65536","-o",name+".olean",src.name]
        print("+",*cmd,flush=True)
        result=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        text=result.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
        print(text,flush=True); print("EXIT",result.returncode,name,flush=True)
        (output/(name+".log")).write_bytes(result.stdout)
        rec.update(command=cmd,exit_status=result.returncode,stdout_sha256=digest(result.stdout),
            warnings=[line for line in text.splitlines() if "warning:" in line])
        if result.returncode==0:
            axes=dict(re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.M))
            assert all({a.strip() for a in item.split(",") if a.strip()}<=allow for item in axes.values()),axes
            requested={s.split()[2] for s in raw.decode().splitlines() if s.startswith("#print axioms ")}
            assert requested<=set(axes),(name,requested-set(axes))
            assert "sorryAx" not in text and "declaration uses 'sorry'" not in text
            rec.update(axioms=axes,object_sha256=digest((work/(name+".olean")).read_bytes()))
            checked=output/"verified";checked.mkdir(exist_ok=True)
            for path in work.glob(name+".*"):
                if path.is_file():shutil.copyfile(path,checked/path.name)
            okay.add(name)
    (output/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
assert set(ds)==okay,sorted(set(ds)-okay)

"""Grade canonical physical counts and endpoint-deletion reductions, retaining independent branches."""
from collections import OrderedDict
from hashlib import sha1, sha256
from pathlib import Path
import json, os, re, shutil, subprocess, sys, zipfile

project, work, receipt, canonical = [Path(x).resolve() for x in sys.argv[1:5]]
packet = Path(__file__).resolve().parent
run = packet.parents[1]
work.mkdir(parents=True, exist_ok=True)
receipt.mkdir(parents=True, exist_ok=True)
digest = lambda raw: sha256(raw).hexdigest()
def blob(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def git(where, *args):
    return subprocess.check_output(["git","-C",str(where),*args],text=True).strip()
def committed(path):
    expected = git(path.parent,"rev-parse","HEAD:./"+path.name)
    raw = subprocess.check_output(["git","-C",str(path.parent),"cat-file","blob",expected])
    assert blob(raw)==expected,(path,expected)
    return expected,raw

formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib = "0df444a360eaa60ab8c11dca51a86af692955474"
assert git(project,"rev-parse","HEAD") == formal
assert git(project/".lake/packages/mathlib","rev-parse","HEAD") == mathlib
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
source_digest = "dbd51d6176978b2a6a89be618e5deb0843295f57"
assert digest(canonical.read_bytes()) == "706edf947ac8e101fd9ff395b153d3a2067dc4ea285118fbc0b5e8cb84254585"
target = work/"OMAStatements"
target.mkdir(exist_ok=True)
with zipfile.ZipFile(canonical) as archive:
    for name in archive.namelist():
        key = Path(name).name
        if key.startswith("S_erdos_132.") and "/canonical-object/" in "/"+name:
            (target/key).write_bytes(archive.read(name))
assert blob((target/"S_erdos_132.lean").read_bytes()) == source_digest
assert digest((target/"S_erdos_132.olean").read_bytes()) == "4fa760fc73cd06526adfc2413e99a54fb118d65573103aa8f4b50ffa314e48dc"

roots = OrderedDict()
for name in ["CollinearRare","FrequencyBudget","OddRareMass","ScarceColourCover","OddScarceCore","ThirteenFrequency"]:
    roots[name] = run/("lines" if name=="CollinearRare" else "finite")/(name+".lean")
for name in ["PlanarGram","TwelveAxialMetric","TriangularModels","SevenLengthCensusCore","FifteenLatticeCensus"]:
    roots[name]=run/"finite"/(name+".lean")
for name in ["DeletionAverages","DeletionLists","DeletionEdgeLists","UpperPairClasses","CompleteOrientations",
             "ProjectDeletionRows","ClassifiedDeletionGraphs","UnlabelledDeletionHistograms","HistogramObstructions",
             "WholeColouringObstructions","CanonicalListCounts","CanonicalMeasuredLabels","EndpointDeletions","PhysicalLatticeParents"]:
    roots[name] = packet/(name+".lean")
# Optional already-validated regular polygon implementation. Only add the downstream boundary
# after checking that the previous native artifact corresponds to one of the exact W50 sources.
if len(sys.argv)>5:
    cached = Path(sys.argv[5]).resolve()
    regular_sources = [packet/"RegularDeletion.lean",packet/"regular-complex-algebra"/"RegularDeletion.lean"]
    records = json.loads((cached/"receipt.json").read_text())
    for name, attempt in records["attempts"].items():
        if attempt["exit_status"]:continue
        d = cached/name
        raw = (d/"RegularDeletion.lean").read_bytes()
        assert raw in [committed(s)[1] for s in regular_sources]
        assert digest(raw)==attempt["source_sha256"]
        assert digest((d/"RegularDeletion.olean").read_bytes())==attempt["olean_sha256"]
        for f in d.glob("RegularDeletion.*"):
            if f.is_file():shutil.copyfile(f,work/f.name)
        roots["RegularEndpointBoundary"]=packet/"RegularEndpointBoundary.lean"
        roots["SixteenFromFifteen"]=packet/"SixteenFromFifteen.lean"
        break

if "RegularEndpointBoundary" not in roots:
    roots["RegularDeletion"]=packet/"RegularDeletion.lean"
    roots["RegularEndpointBoundary"]=packet/"RegularEndpointBoundary.lean"
    roots["SixteenFromFifteen"]=packet/"SixteenFromFifteen.lean"
roots["RegularOrbitFibre"]=packet/"RegularOrbitFibre.lean"
roots["FourteenLatticeCensus"]=run/"finite"/"FourteenLatticeCensus.lean"
roots["PhysicalAxialRarity"]=packet/"PhysicalAxialRarity.lean"

env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",
    *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])))
records = {"lean":version,"formal":formal,"mathlib":mathlib,"worker_head":git(packet,"rev-parse","HEAD"),
           "canonical_blob":source_digest,"canonical_artifact":16146042474,"modules":{}}
okay = {"OMAStatements.S_erdos_132"}
if "RegularDeletion" not in roots:
    okay.add("RegularDeletion")
approved = {"propext","Classical.choice","Quot.sound"}
for name, path in roots.items():
    expected,raw = committed(path)
    contents = raw.decode()
    local = [part for line in contents.splitlines() if line.startswith("import ")
             for part in line.split()[1:] if part in roots]
    dst, obj = work/(name+".lean"),work/(name+".olean")
    dst.write_bytes(raw)
    rec={"source_sha256":digest(raw),"source_blob":expected}
    records["modules"][name]=rec
    missing=[m for m in local if m not in okay]
    if missing:
        print("BLOCKED",name,missing,flush=True)
        rec["blocked_by"]=missing
    else:
        cmd=["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
        print("+",*cmd,flush=True)
        p=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=p.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
        print(log,flush=True); print("EXIT",p.returncode,name,flush=True)
        (receipt/(name+".log")).write_bytes(p.stdout)
        rec.update(command=cmd,exit_status=p.returncode,stdout_sha256=digest(p.stdout))
        if p.returncode==0:
            audits=dict(re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M))
            assert "sorryAx" not in log and "declaration uses" not in log
            for key,axes in audits.items():
                assert {a.strip() for a in axes.split(",") if a.strip()}<=approved,(key,axes)
            requested={line.split()[2] for line in contents.splitlines() if line.startswith("#print axioms ")}
            assert requested<=set(audits),(name,requested-set(audits))
            rec.update(object_sha256=digest(obj.read_bytes()),axioms=audits)
            out=receipt/"verified";out.mkdir(exist_ok=True)
            for f in work.glob(name+".*"):
                if f.is_file():shutil.copyfile(f,out/f.name)
            okay.add(name)
    (receipt/"receipt.json").write_text(json.dumps(records,indent=2)+"\n")
assert set(roots)<=okay, sorted(set(roots)-okay)

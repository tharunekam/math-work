"""Validate both layers of the original platform Ramsey archive against immutable Git sources."""
from hashlib import sha1, sha256
from pathlib import Path
import json, re, subprocess, sys, zipfile

base = Path(__file__).resolve().parent
repo, formal = map(Path, sys.argv[1:3])
original = (base / "original.zip").read_bytes()
digest = lambda x: sha256(x).hexdigest()
oid = lambda x: sha1(b"blob " + str(len(x)).encode() + b"\0" + x).hexdigest()
assert len(original) == 185474 and digest(original) == "979f5456650cbfb5f06e9199dc567b62b1facb646454c7250f7f3435fbce958a"
with zipfile.ZipFile(base / "original.zip") as archive:
    files = {name: archive.read(name) for name in archive.namelist() if not name.endswith("/")}
sums = {path.removeprefix("./"): h for h, path in [s.split("  ", 1) for s in files["SHA256SUMS"].decode().splitlines()]}
assert set(sums) == set(files) - {"SHA256SUMS"} and all(digest(files[n]) == h for n, h in sums.items())
core = json.loads(files["verification.json"])
square = json.loads(files["square/verification.json"])
head = "f160a4c06dad3587a962a1c4bdbecc0941fe8022"
mathlib = "0df444a360eaa60ab8c11dca51a86af692955474"
packet = "research/math-fleet/workers/w103-ramsey-prime-band/"
assert core["candidate_head"] == square["source_commit"] == head
assert core["mathlib_base"] == core["mathlib_base_expected"] == square["mathlib"] == mathlib
assert core["compiler"] == square["compiler"] == files["lean-version.txt"].decode().strip()
assert "version 4.33.1" in core["compiler"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in core["compiler"]
assert core["research_base"] == "9d1f0132d956ee086a3be952533e94b569dcf444" and core["formal_base"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
allowed = {"propext", "Classical.choice", "Quot.sound"}
def gitcheck(project, ref, path, raw):
    expected = subprocess.check_output(["git", "-C", str(project), "rev-parse", ref+":"+path], text=True).strip()
    assert oid(raw) == expected, (path, ref, oid(raw), expected)
    return expected
def axioms(log):
    return {n: sorted(a.strip() for a in vv.split(",") if a.strip()) for n, vv in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log.decode())}
assert core["verification"] == "accepted" and len(core["order"]) == 65
assert len(core["direct_sources"]) == 67 and len(core["checked_theorems"]) == 21
provenance = {}
for name, row in core["direct_sources"].items():
    if "formal_sha256" in row:
        source = files["sources/"+row["path"]]
        assert digest(source) == row["formal_sha256"]
        provenance[name] = gitcheck(formal,core["formal_base"],row["path"],source)
    else:
        source = files["sources/"+name+".lean"]
        assert digest(source) == row["staged_sha256"] == row["original_sha256"]
        provenance[name] = gitcheck(repo,head if (row["path"].startswith(packet) or name in {"RamseyColorings", "RamseyThreshold"}) else core["research_base"],row["path"],source)
    assert re.fullmatch("[0-9a-f]{64}", row["object_sha256"])
for name, row in core["steps"].items():
    assert digest(files["logs/"+name+".txt"]) == row["stdout_sha256"]
    assert row["exit"] == 0, name
main_axioms = axioms(files["logs/Reimport.txt"])
assert set(main_axioms) == set(core["checked_theorems"]) and all(set(a)<=allowed for a in main_axioms.values())
assert square["verification"] == "partial" and len(square["sources"]) == 17
for name, row in square["sources"].items():
    source = files["square/sources/"+name+".lean"]
    assert digest(source) == row["sha256"]
    provenance["square/"+name] = gitcheck(repo,head,packet+"square/"+name+".lean",source)
for name, row in square["steps"].items():
    assert digest(files["square/"+name+".log"]) == row["sha256"]
square_axioms = {}
for module, state in square["modules"].items():
    if state != "accepted":
        assert square["steps"][module]["exit"] != 0 and state == "compile failed"
        continue
    assert square["steps"][module]["exit"] == 0 and square["steps"]["fresh-"+module]["exit"] == 0
    ax = axioms(files["square/fresh-"+module+".log"])
    assert set(ax) == set(square["sources"][module]["declarations"]) and all(set(a)<=allowed for a in ax.values())
    square_axioms.update(ax)
assert square_axioms == square["theorems"] and len(square_axioms) == 5
assert [n for n,s in square["modules"].items() if s!="accepted"] == ["EndpointFriendship","SquarePlatformRamsey","NativeParsons"]
assert b"Unknown identifier `ApexExtremal.directed_of_maximum`" in files["square/EndpointFriendship.log"]
summary = {"main_verdict":"accepted","square_verdict":"partial","overall_job_conclusion":"failure","run":47540567824,"job":145737664893,"artifact":15945720444,
    "archive_sha256":digest(original),"archive_git_blob":oid(original),"source_commit":head,"compiler":core["compiler"],"mathlib":mathlib,
    "formal_commit":core["formal_base"],"research_base":core["research_base"],"archive_member_count":len(files),"member_sha256":{n:digest(v) for n,v in files.items()},
    "exact_git_source_blobs":provenance,"main_source_modules":65,"main_formal_prerequisites":2,"main_theorem_axioms":main_axioms,
    "square_module_verdicts":square["modules"],"square_theorem_axioms":square_axioms}
print(json.dumps(summary,indent=2))

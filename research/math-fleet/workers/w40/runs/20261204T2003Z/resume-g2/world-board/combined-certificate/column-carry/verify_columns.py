"""Check the physical first three transitions of the 220-stage proof with ordinary Lean."""
from hashlib import sha256
from io import BytesIO
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from urllib.request import Request, urlopen
from zipfile import ZipFile

def digest(b):
    return sha256(b).hexdigest()

def fetch(url):
    req = Request(url, headers={"User-Agent": "W40-column-replay", "Accept": "application/vnd.github+json"})
    req.add_unredirected_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    with urlopen(req, timeout=180) as f:
        return f.read()

stage = Path("stage").resolve()
stage.mkdir()
here = Path(__file__).resolve().parent
candidate = lzma.decompress(next(here.parent.glob("*.lean.xz")).read_bytes())
assert digest(candidate) == "6b0fab7bdc91841539cc22f3f4564be4a537b9fb66824adea6ab962a23373bc7"
source = candidate.decode()
lean = str(Path(sys.argv[1]).resolve())
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
records = {}
archives = {}
for run, archive, pin in [(47470385112,15911138037,"b219eef8e541e3ce68731283cb2e275f835088845d028c551c6b3fec7c45d9f0"),
                          (47470724815,15910664486,"a169763e49549254710e2db9c2fa0b441cb2cececf15009756fc9cf84f726e16")]:
    url = "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/" + str(archive)
    meta = json.loads(fetch(url))
    assert meta["workflow_run"]["id"] == run and meta["digest"] == "sha256:"+pin
    raw = fetch(url+"/zip")
    assert digest(raw) == pin and len(raw) == meta["size_in_bytes"]
    archives[str(archive)] = {"run":run, "sha256":pin, "bytes":len(raw)}
    with ZipFile(BytesIO(raw)) as z:
        for n in z.namelist():
            basename = Path(n).name
            if basename.endswith(".olean") or basename == "Combined.lean":
                assert re.fullmatch(r"[A-Za-z0-9_]+\.(lean|olean)",basename)
                target=stage/basename
                if target.exists() and target.read_bytes()!=z.read(n):
                    assert basename == "DisjointInitial.olean" and run == 47470724815
                target.write_bytes(z.read(n))
assert digest((stage/"Common.olean").read_bytes())=="469d40db1ed31d59649f618d7fe88f20d43f19f80476901027274d9e06cff5df"
assert digest((stage/"Joined0x1899.olean").read_bytes())=="9d0a41ee4eb504848ff63cf50b0b8aa0a28774895e6d82eff22ce8b1cc3c6be3"
if not (stage/"Combined.olean").is_file():
    raise ValueError("Combined.olean unavailable in authenticated source artifact")
for name in ["def put ", "def intersectFalse ", "def visit ", "def sweep "]:
    start=source.index(name,source.index("namespace W40PackedBoard"))
    print("ORIGINAL "+source[start:start+440], flush=True)
decls = re.findall(r"def b(\d+) := advance (\w+) (\d+) (\d+) \(by",source)
assert len(decls) == 220 and decls[:3] == [("1","initial","0","1"),("2","b1","1","1"),("3","b2","2","1")]
for record in decls[:3]:
    assert "def b"+record[0]+" := advance "+record[1]+" "+record[2]+" "+record[3] in (stage/"Combined.lean").read_text()

pruned = "--pruned" in sys.argv[2:]
prefix = "PrunedCarry" if pruned else "ColumnCarry"
ns = "W40PrunedCarry" if pruned else "W40ColumnCarry"
patchtype = "Patch" if pruned else "Log"
replay = "unpack" if pruned else "replay"
shutil.copyfile(here/(prefix+".lean"),stage/(prefix+".lean"))
opts = "set_option maxRecDepth 100000\nset_option maxHeartbeats 100000000\n"
def check(label, text=None, executable=False):
    if text is not None:
        (stage/(label+".lean")).write_text(text)
    cmd = [lean,"-j1","-DElab.async=false","-s","131072"]
    cmd += ["--run",label+".lean"] if executable else ["-o",label+".olean",label+".lean"]
    start=time.monotonic()
    p=subprocess.run(["/usr/bin/time","-o",label+".rss","-f","%M"]+cmd,cwd=stage,
                     env=dict(os.environ, LEAN_PATH=str(stage)),text=True,capture_output=True)
    obj=stage/(label+".olean")
    rec=dict(command=cmd,exit=p.returncode,seconds=round(time.monotonic()-start,3),
             peak_rss_kib=int((stage/(label+".rss")).read_text().splitlines()[-1]),
             stdout=p.stdout,stderr=p.stderr,source_sha256=digest((stage/(label+".lean")).read_bytes()),
             object_sha256=digest(obj.read_bytes()) if obj.exists() else None,
             object_bytes=obj.stat().st_size if obj.exists() else None)
    records[label]=rec
    print("W40_DELTA_CHECK "+json.dumps({label:rec}),flush=True)
    (stage/"checks.json").write_text(json.dumps(records,indent=2)+"\n")
    if p.returncode or p.stderr or "warning:" in p.stdout or "sorryAx" in p.stdout:
        raise ValueError("Failed "+label)
check(prefix)
for i in range(1,4):
    prev="initial" if i==1 else f"b{i-1}"
    old=f"W40WaveTape.{prev}" if i==1 else f"W40DeltaStages.s{i-1}"
    original=source[source.index("def b"+str(i)+" := advance"):].split("case e => conv => lhs; reduce)",1)[0]+"case e => conv => lhs; reduce)"
    baseline=original.replace("def b"+str(i)+" :=","def reconstructed"+str(i)+" :=")
    baseline="import Combined\n"+opts+"namespace W40WaveTape\n"+baseline+"\nend W40WaveTape\n"
    check("Full"+str(i),baseline)
    module=prefix if i==1 else "Delta"+str(i-1)
    text="import "+module+"\n"+opts+f"namespace W40DeltaStages\nopen {ns}\n"
    text+=f"def p{i} : {{p : {patchtype} // changes ((W40RiceTape.span {i-1} 1).map W40Joint.read) W40WaveTape.mask {old}.val = p}} := by\n"
    text+="  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n"
    text+=f"def s{i} := carry {old} {i-1} 1 p{i}\nend W40DeltaStages\n"
    text+=f"#print axioms W40DeltaStages.s{i}\n"
    check("Delta"+str(i),text)
    facts="import Delta"+str(i)+"\n"+opts+f"namespace W40DeltaStages\nopen W40PackedBoard {ns}\n"
    facts+=f"theorem e{i} : s{i}.val = W40WaveTape.b{i}.val := by\n"
    facts+=f"  change {replay} {old}.val p{i}.val = W40WaveTape.b{i}.val\n  rw [← p{i}.property, replay_changes]\n"
    if i>1:
        facts=facts.replace("import Delta"+str(i),f"import Delta{i}\nimport Eq{i-1}")
        facts+=f"  all_goals rw [e{i-1}]\n"
    facts+="  all_goals rfl\nend W40DeltaStages\n"
    facts+=f"#print axioms W40DeltaStages.e{i}\n"
    check("Eq"+str(i),facts)
    stats=f"""import Delta{i}
open W40ColumnCarry W40DeltaStages W40PackedBoard
def main : IO Unit := do
  let p := p{i}.val
  let keys := (p.map (fun a => key a.1)).eraseDups
  let old := {old}.val
  let newBoard := s{i}.val
  let changed := (List.range 2080).filter (fun k => W40MaskTrie.get old.bits k != W40MaskTrie.get newBoard.bits k)
  unless keys.length == changed.length && keys.all (fun k => changed.contains k) do
    throw (IO.userError "signed-literal change set mismatch")
  IO.println s!"stage={i} rows={{(W40RiceTape.span {i-1} 1).length}} effective_writes={{p.length}} distinct_changed_columns={{keys.length}}"
"""
    if pruned:
        stats=f"""import Delta{i}
open W40PrunedCarry W40DeltaStages W40PackedBoard
def main : IO Unit := do
  let p := p{i}.val
  let old := {old}.val
  let newBoard := s{i}.val
  let changed := (List.range 2080).filter (fun k => W40MaskTrie.get old.bits k != W40MaskTrie.get newBoard.bits k)
  let entries := columnCount old.bits p.tree
  unless entries == changed.length do throw (IO.userError "sparse column count disagrees with actual masks")
  IO.println s!"stage={i} rows={{(W40RiceTape.span {i-1} 1).length}} patch_values={{entries}} distinct_changed_columns={{changed.length}}"
"""
    check("Stats"+str(i),stats,True)
result=dict(candidate_sha256=digest(candidate),candidate_bytes=len(candidate),total_stages=len(decls),
            representation=("pruned trie" if pruned else "effective write list"),git_head=os.environ["GITHUB_SHA"],workflow_run=os.environ["GITHUB_RUN_ID"],lean_version=version,
            archives=archives,combined_object_sha256=digest((stage/"Combined.olean").read_bytes()),records=records)
(stage/"verified.json").write_text(json.dumps(result,indent=2)+"\n")
print("W40_COLUMN_CARRY_VERIFIED "+json.dumps(result,separators=(",",":")),flush=True)

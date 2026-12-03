"""Read-only audit of the source, both finite dispatches and official check evidence. Never runs Lean."""
from pathlib import Path
import argparse, datetime, hashlib, json, math, re, subprocess

p = argparse.ArgumentParser()
p.add_argument("--commit")
p.add_argument("--accepted", action="store_true")
p.add_argument("--sha256", required=True)
p.add_argument("--blob", required=True)
p.add_argument("--bytes", type=int, required=True)
p.add_argument("--run-id", required=True)
p.add_argument("--lint", default="receipts/final-lint.json")
args = p.parse_args()
root = Path(__file__).resolve().parents[1]
review = root / "review"
work = root.parent
runtime = work / "runtime"
checker = runtime / "checker"
formal = runtime / "formal"
upstream = work / "w07-next/up.git"
proof = "proofs/oeis-a292570.R1.H1.lean"
target = "OMA.R_oeis_a292570_R1.H1"
thm = "OMA.solution"
sha = lambda data: hashlib.sha256(data).hexdigest()
gitblob = lambda data: hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
def git(repo, *a):
    return subprocess.check_output(["git", "-C", str(repo), *a])
def rev(repo, key):
    return git(repo, "rev-parse", key).decode().strip()
def load(path):
    return json.loads(path.read_bytes())
def dump(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")

source = (root / proof).read_bytes()
assert source == (checker / proof).read_bytes()
assert len(source) == args.bytes and sha(source) == args.sha256
assert gitblob(source) == args.blob
first_rejected = "719684b317235cb3c9446ea2b70ac64fecbea459"
original = git(upstream,"show",first_rejected+":"+proof)
orig_lines = original.splitlines(keepends=True)
new_lines = source.splitlines(keepends=True)
assert len(orig_lines)==len(new_lines)
changes = [(i,old,new) for i,(old,new) in enumerate(zip(orig_lines,new_lines),start=1) if old!=new]
assert len(changes)==126
for i,old,new in changes:
    assert 1196 <= i <= 1321 and old.startswith(b"  ") and old[2:]==new and new.lstrip().startswith("· ".encode())

parts = {}
sections = []
for item in load(root / "assembly.json")["parts"]:
    name = item["path"]
    data = (root / name).read_bytes()
    assert len(data) == item["bytes"] and sha(data) == item["sha256"]
    parts[name] = sha(data)
    if name.startswith("classification/"):
        line, data = data.split(b"\n",1)
        assert line == b"import OMAReductions.R_oeis_a292570_R1"
        data = data.lstrip(b"\n")
    sections.append(data.rstrip() + b"\n")
sections.append(b"theorem OMA.solution : OMA.R_oeis_a292570_R1.H1 :=\n  A292570.solution_of_cover A292570.actualCovers\n")
assert b"\n".join(sections) == source
s = source.decode()
assert re.findall(r"^import (.*)", s, re.M) == ["OMAReductions.R_oeis_a292570_R1"]
assert re.findall(r"^namespace (.*)", s, re.M) == ["A292570"] * 12
assert not re.search(r"\b(sorry|admit|axiom|unsafe|main|H2|native_decide|ofReduceBool|exact_mod_cast_unsafe|run_tac|run_cmd|extern|opaque|partial|initialize|builtin_initialize|implemented_by|elab|macro|syntax|notation|axioms|attribute)\b|#|@\[", s)
assert re.findall(r"^set_option (.*)", s,re.M) == ["maxRecDepth 50000 in", "maxHeartbeats 0 in"]
trust_files = ["tools/check.sh","tools/lint.py","tools/oma_audit.lean","tools/oma_stage.lean","tools/proof_checkout.py","data/catalog.json","statements/oeis-a292570.lean","reductions/oeis-a292570.R1.lean"]
base = "046b32a820cf98ee1e2fcd91ce8d3ca2dfc50d3e"
revision = "a863f1f4d19cd28d108a7c9d19934c556da2caff"
assert rev(checker,"HEAD") == revision
trusted = {}
for name in trust_files:
    data = (checker/name).read_bytes()
    blob = gitblob(data)
    assert blob == rev(checker,revision+":"+name) == rev(upstream,base+":"+name)
    trusted[name] = {"git_blob":blob,"sha256":sha(data)}
for name, blob, path, pinned in [
    ("statements/oeis-a292570.lean","e1837d2a2bb534af8a806c5914de81e70b91823f","OMAStatements/S_oeis_a292570.lean","statement.lean"),
    ("reductions/oeis-a292570.R1.lean","5d225c5b30b11e79ee6a1dfec9b54d2ed47b0177","OMAReductions/R_oeis_a292570_R1.lean","reduction.lean"),
]:
    assert gitblob((checker/name).read_bytes()) == blob
    assert (checker/name).read_bytes() == (formal/path).read_bytes() == (work/"a292570-scout"/pinned).read_bytes()
results = {}
for audit,stdout in [("decimal-audit.json","decimal-audit.stdout"),("lean-data-audit.json",None),("decimal-emitted-audit.json","decimal-emitted.stdout")]:
    d = load(review/audit)
    for f, digest in (d.get("files") or d["inputs"]).items():
        path = work.parent / f if f.startswith("active-work/") else root/f
        assert sha(path.read_bytes()) == digest
    if stdout:
        assert d["exit_code"] == 0 and d["result"] == load(review/stdout)
        assert d["result"]["checked_inputs"] == 3265920 and d["result"]["direct_decimal_failures"] == d["result"]["misses"] == 0
    results[audit] = sha((review/audit).read_bytes())
def dispatch(prefix, stop, branch, leaf, n):
    text = s.split(prefix,1)[1].split(stop,1)[0]
    nodes = []
    for line in text.splitlines():
        b = re.search(branch,line)
        l = re.search(leaf,line)
        if b:
            nodes.append(("branch", int(b[1])))
        elif l:
            nodes.append(("leaf", tuple(map(int,l.groups()))))
    index=0
    leaves=[]
    def walk(lo, hi):
        nonlocal index
        kind, value = nodes[index]
        index += 1
        if kind == "branch":
            assert lo < value < hi
            walk(lo,value)
            walk(value,hi)
        else:
            assert value[0] == lo
            if len(value)==1:
                assert hi == lo+16
            else:
                assert value == (lo,hi-lo,lo)
            leaves.append((lo,hi))
    walk(0,n)
    assert index == len(nodes)
    return leaves
rows = dispatch("private theorem actualRowsChecked","theorem solution_of_cover",r"by_cases h\d+ : i < (\d+)",r"exact rowsRange_get i (\d+) (\d+) \(by omega\) \(by omega\) rb(\d+)",1784)
facts = [tuple(map(int,m)) for m in re.findall(r"private theorem rb(\d+) : rowsRange (\d+) (\d+) = true := by decide \+kernel", s)]
assert facts == [(a,a,b-a) for a,b in rows] and len(rows) == 56
keys = dispatch("theorem actualCovers :","end A292570",r"by_cases h\d+ : i.val < (\d+)",r"exact fromPacket i.val (\d+) \(by omega\) \(by omega\) \(by decide \+kernel\)",1024)
assert len(keys)==64
# Verify the concrete Lean branch layout that caused the first official rejection.
lines = iter(s.split("  intro i\n  by_cases h512 : i.val < 512\n")[1].split("\nend A292570")[0].splitlines())
def branch_layout(lo,hi,indent):
    line=next(lines)
    anchor = " " * indent + "· "
    if hi-lo==16:
        assert line==anchor+f"exact fromPacket i.val {lo} (by omega) (by omega) (by decide +kernel)"
    else:
        mid=(lo+hi)//2
        assert line==anchor+f"by_cases h{mid} : i.val < {mid}"
        branch_layout(lo,mid,indent+2)
        branch_layout(mid,hi,indent+2)
branch_layout(0,512,2)
branch_layout(512,1024,2)
assert not any(line.strip() for line in lines)

valid=[i for i in range(1024) if i.bit_count()==5]
totals = {n:sum(1 for i in valid if (120 if i&1 else 96)==n) for n in (96,120)}
assert len(valid)==252 and totals == {96:126,120:126}
assert sum(120 * n * k for n,k in totals.items()) == 9*math.factorial(9) == 3265920
pilots={}
for name,file in [("pilot","CombinedPilot.lean"),("generic-32","GenericPilot.lean"),("packet","PacketPilot.lean")]:
    path=root/"coverage"/(name+"-receipt.json")
    r=load(path)
    assert sha((root/"coverage"/file).read_bytes())==r["file_sha256"]
    pilots[name]={"receipt_sha256":sha(path.read_bytes()), "source_sha256":r["file_sha256"], "exit_code":r["exit_code"]}
assert [e["exit_code"] for e in pilots.values()]==[0,1,0]
pp=(root/"coverage/PacketPilot.lean").read_bytes()
for k in ["symbolic/Interface.lean","coverage/Masks.part","coverage/Halves.part","coverage/Lanes.part","coverage/Packed.part","coverage/Fast.part","coverage/SplitSound.part"]:
    assert (root/k).read_bytes() in pp
frozen_lint=load(root/args.lint)
assert frozen_lint["source_sha256"]==sha(source) and ("proof_git_blob" not in frozen_lint or frozen_lint["proof_git_blob"]==gitblob(source)) and frozen_lint["exit_code"]==0
assert frozen_lint["result"]["target"]==target and frozen_lint["result"]["theorem"]==thm and frozen_lint["result"]["errors"]==[]
runid=args.run_id
run=root/"receipts"/runid
receipt=load(run/"checker-receipt.json")
assert receipt["source_sha256"]==sha(source) and receipt["source_git_blob"]==gitblob(source) and receipt["source_bytes"]==len(source)
assert receipt["checker_revision"]==revision and receipt["target"]==target and receipt["theorem"]==thm
assert receipt["command"]==[str(runtime/"run"),"check",proof,str(runtime/("verdict-a292570-h1-"+runid+".json"))]
assert receipt["formal_conjectures_revision"]==rev(formal,"HEAD")=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert receipt["mathlib_revision"]==rev(formal/".lake/packages/mathlib","HEAD")=="0df444a360eaa60ab8c11dca51a86af692955474"
assert receipt["lean_toolchain"]==(formal/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.1"
assert "canonical runtime lock acquired" in (run/"stderr.txt").read_text()
for k,v in receipt["trusted_checker_inputs"].items():
    assert trusted[k]==v
assert receipt["private_runner_sha256"]==sha((runtime/"run").read_bytes())
assert receipt["pinned_lock_adapter_sha256"]==sha((runtime/"runtime_lock.sh").read_bytes())
commitdata=None
if args.commit:
    commit=rev(upstream,args.commit+"^{commit}")
    assert commit == args.commit and rev(upstream,commit+"^")==base
    assert git(upstream,"show","-s","--format=%P",commit).decode().strip()==base
    patch=(root/"publication/candidate.patch").read_bytes()
    assert patch==git(upstream,"diff",base,commit)
    meta=load(root/"submission-preparation.json")
    assert meta["candidate_head"]==commit and meta["candidate_tree"]==rev(upstream,commit+"^{tree}")
    assert meta["proof_sha256"]==sha(source) and meta["proof_git_blob"]==gitblob(source)
    assert meta["official_run"]==runid and meta["upstream_base"]==base
    assert rev(upstream,meta["local_ref"])==commit
    assert git(upstream,"diff","--name-status",base,commit).decode().strip()=="A\t"+proof
    assert git(upstream,"show",commit+":"+proof)==source
    entry=git(upstream,"ls-tree",commit,proof).decode().strip()
    assert entry=="100644 blob "+gitblob(source)+"\t"+proof
    commitdata={"commit":commit,"tree":rev(upstream,commit+"^{tree}"),"parent":base,"delta":"One ordinary file added","added":proof,"patch_sha256":sha(patch),"local_ref":meta["local_ref"]}
official=None
if args.accepted:
    assert commitdata
    vp=run/"verdict.json"
    verdict=load(vp)
    assert vp.read_bytes()==(runtime/("verdict-a292570-h1-"+runid+".json")).read_bytes()
    assert receipt["state"]=="finished" and receipt["exit_code"]==0 and receipt["bindings_unchanged"]
    assert receipt["source_sha256_after"]==receipt["checker_source_sha256_after"]==sha(source)
    assert receipt["trusted_checker_inputs"]==receipt["trusted_checker_inputs_after"]
    assert receipt["official_verdict"]==verdict and receipt["verdict_sha256"]==sha(vp.read_bytes())
    assert verdict["verdict"]=="accepted" and verdict["ok"] and verdict["errors"]==[] and verdict["type"]=="step" and verdict["polarity"]=="proof"
    assert verdict["theorem"]==thm and verdict["target"]==target and verdict["file"]==proof
    assert verdict["imports"]=="OMAReductions.R_oeis_a292570_R1" and verdict["prerequisite"]=="reductions/oeis-a292570.R1.lean"
    assert verdict["reason"]=="kernel accepted; axioms within propext, Classical.choice, Quot.sound"
    ax=re.findall(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]",verdict["log"])
    assert len(ax)==1
    axioms=[name.strip() for name in ax[0].split(",")]
    assert len(axioms)==len(set(axioms)) and set(axioms)<={"propext","Classical.choice","Quot.sound"}
    official={"verdict":"accepted","run_id":runid,"receipt_sha256":sha((run/"checker-receipt.json").read_bytes()),"verdict_sha256":sha(vp.read_bytes()),"actual_axioms":axioms,"reason":verdict["reason"],"submitted_source_hash_unchanged":True,"checker_inputs_unchanged":True,"wall_seconds":receipt["wall_seconds"]}
report={"state":"official_checked" if official else "independent_source_review_complete_official_verdict_pending","reviewed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"reviewer":"a292570_final_review; independent of all proof, certificate, numerical and checker authors","proof":proof,"theorem":thm,"target":target,"bytes":len(source),"sha256":sha(source),"git_blob":gitblob(source),"parts":parts,"parts_exactly_reassemble_source":True,"delta_from_rejected_candidate":{"commit":first_rejected,"changed_lines":len(changes),"change":"Every changed line removes exactly two initial spaces before a branch bullet; the root bullet column and child columns now follow Lean tactic layout. Other bytes and all declarations are identical."},"checker_revision":revision,"fresh_base":base,"trusted_same_at_checker_and_base":trusted,"source_review":load(review/"final-semantics.json"),"finite_dispatch":{"row_checks":1784,"row_packets":len(rows),"key_checks":1024,"key_packets":len(keys),"five_plus_five_keys":len(valid),"low_permutations_per_valid_key":120,"high_orders_per_key_frequency":totals,"all_admissible_inputs":3265920},"certificate_audit_sha256":results,"pilot_bindings":pilots,"prior_failed_generic_pilot_is_separate":True,"original_lint_sha256":sha((root/args.lint).read_bytes()),"official_run_id":runid,"git_candidate":commitdata,"official_result":official,"review_code_sha256":sha(Path(__file__).read_bytes())}
name="final-verdict.json" if official else "final-provisional.json"
dump(review/name,report)
print(json.dumps({k:report[k] for k in ["state","sha256","git_blob","git_candidate","official_result"]}))

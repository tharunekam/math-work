"""Elaborate every reduced original progression in each of the twelve quarter CNFs."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "extrema"))
from check import BASE, COMPILER, PIN, audit, kernel
from quarter import formula, profiles
from annotate_cnf import dimacs

NS = "Erdos142Interval90.GeometricSubstitution"

def render(out, m):
    wires, clauses, witnesses = formula(m)
    entries = []
    for mask, evidence in sorted(witnesses.items()):
        typ, *args = evidence
        assert typ in ("progression", "emptySite")
        entries.append("  ⟨" + str(mask) + ", ." + typ + " " + " ".join(map(str,args)) + "⟩")
    physical = [row[0][1] for row in clauses if row[0][0] == "excluded"]
    assert physical == sorted(witnesses)
    name = "QuarterRows" + str(m)
    body = [
        "import QuarterProjection", "", "namespace " + NS + "." + name,
        "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 32768", "",
        "def rows : List Entry := [", ",\n".join(entries) + "]", "",
        f"theorem original_rows : rows.all (approved (yesQuarter {m}) (noQuarter {m}) 90) = true := by",
        "  decide +kernel", "",
        "theorem conditional (cover : ∀ {u : Nat → Bool}, Free u 90 → 41 ≤ count u 0 90 →",
        "    ∃ b ∈ rows.map Entry.mask, Contains u 90 b) {s : Nat → Bool} (free : Free s 90)",
        f"    (fixed : mask (fun i => s (4*i)) 0 23 = {m}) : count s 0 90 ≤ 40 :=",
        "  quarter_upper original_rows cover free fixed",
        "#print axioms original_rows", "#print axioms conditional", "end " + NS + "." + name, ""]
    (out/(name+".lean")).write_text("\n".join(body))
    kernel(out,name)
    return dict(module=name, profile=m, physical_rows=len(physical), variables=len(wires),
                clauses=len(clauses), formula_sha256=hashlib.sha256(dimacs(wires,clauses)).hexdigest())

def main(prior, out):
    out.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
    assert COMPILER in version
    for name in ("IntervalSearch","SpanBounds","Extrema","CatalogueCNF","GeometricSubstitution","QuarterProjection"):
        if name in BASE:
            path, digest = BASE[name]
            raw = (prior/path).read_bytes()
            assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == digest
            (out/(name+".lean")).write_bytes(raw)
        else:
            folder = HERE.parent/"lean" if name=="CatalogueCNF" else HERE
            shutil.copyfile(folder/(name+".lean"),out/(name+".lean"))
        kernel(out,name)
    masks=profiles()
    with ThreadPoolExecutor(2) as pool:
        models=list(pool.map(lambda m:render(out,m),masks))
    assert [row["profile"] for row in models]==masks and len(masks)==12
    seq=[("QuarterProjection",NS+".quarter_signs"),("QuarterProjection",NS+".quarter_upper")]
    for row in models:
        name=row["module"]
        seq.extend((name,NS+"."+name+"."+short) for short in ("original_rows","conditional"))
    result=dict(worker=os.environ["GITHUB_SHA"],compiler=version,profiles=models,
                source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob("*.lean"))},
                axioms=audit(out,"AuditPhysicalQuarterRows",seq),exit_status=0)
    (out/"receipt.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":
    main(*(Path(a).resolve() for a in sys.argv[1:]))

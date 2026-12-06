"""Prove all free 90-site completions at each specified original first-half mask."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "census"))
from accepted_capacities import restore_capacities
from census22_slices import bst_source
from forward_tables import render_tables
from native_project import configure
from ranged_catalogue import enumerate_class
from check_tail import main as prove_exceptions

NS = "Erdos142Interval90.Tail.PrefixSearch.Data"


def direct_words(left):
    full = 2**22-1
    banned = 0
    for d in range(1,23):
        banned |= ((left<<d) & (left<<(2*d)) & (left<<(3*d))) >> 45
    available = full ^ (banned & full)
    output = {k: [] for k in range(14)}
    q = available
    while True:
        w = left + (q<<45)
        if not any(w & (w>>d) & (w>>(2*d)) & (w>>(3*d)) for d in range(1,23)):
            output[q.bit_count()].append(w)
        if q == 0:
            return output
        q = (q-1) & available


def run(build, prior, compiler, index):
    plan = json.loads((HERE / "middle/manifest.json").read_bytes())
    assert 0 <= index < len(plan)
    row = plan[index]
    w, population = row["word"], row["population"]
    assert w.bit_count() == population and row["file"] == f"{w}.jsonl"
    raw = (HERE / "middle" / row["file"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["sha256"]
    subprocess.run(["node", str(HERE / "verify_middle.mjs")], check=True)
    exception_words = sorted(left+(q<<45) for left,q,*_ in map(json.loads, raw.splitlines()))
    assert len(set(exception_words)) == len(exception_words) == row["stats"]["physical_cases"]
    stem = f"Middle{index}"
    residual, space = prove_exceptions(build, prior, compiler, "middle",
        (population, raw, stem, "Erdos142Interval90.Tail." + stem))
    stock, version, restore = configure(build,prior,compiler)
    caps = restore_capacities(build,version)["capacities"]
    for name in ("BoundarySites", "IntervalPartition", "ExactPrefixCapacity", "ExactPrefixDecision", "TailPrefixSearch"):
        shutil.copyfile(HERE / (name+".lean"), build / (name+".lean"))
    restore("TailPrefixSearch")

    case_namespace = NS + f".Case{index}"
    def kernel(name, imports, lines, namespace=case_namespace):
        head = ["import "+item for item in imports] + ["", "namespace "+namespace,
                "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
                "open Erdos142Interval90.Tail Erdos142Interval90.Tail.PrefixSearch",
                "set_option maxHeartbeats 0", "set_option maxRecDepth 65536", ""]
        (build/(name+".lean")).write_text("\n".join(head+lines+["", "end "+namespace, ""]),
                                          encoding="utf-8", newline="\n")
        stock.kernel(build,name)

    full_table = render_tables(67, list(range(67)))
    small_table = render_tables(45, caps)
    at = next(i for i,s in enumerate(full_table) if s.startswith("def fastCap "))
    tail = next(i for i,s in enumerate(small_table) if s.startswith("def fastCap "))
    base = stem+"Base"
    kernel(base, ["TailPrefixSearch","ForwardCap44"], full_table[:at]+small_table[tail:])
    lines = []
    bst_source(lines, exception_words)
    lines += [f"private theorem aligned : words = {space}.words := by decide +kernel",
              f"theorem exception_family : Family catalogue.words := by",
              f"  change Family words", f"  rw [aligned]", f"  exact {space}.bounded"]
    data = stem+"Data"
    kernel(data, [base,residual], lines)
    direct = direct_words(w)
    low = 41-population-14
    assert sum(len(direct[k]) for k in range(low,14)) == row["stats"]["valid_prefix67"]

    def one_size(k):
        initial,nodes,tree = enumerate_class(67,45,w,population+k,caps,direct[k],480)
        prefix = stem+f"K{k:02}"
        here = case_namespace+"."+prefix
        leaves, joins = [], []
        def prop(state):
            j,past,banned,need = state
            return (f"ForwardCatalogue.classify fastCap (accepted catalogue) rows "
                    f"{67-j} {j} {past} {banned} {past} {need} = true")
        def emit(state, sub):
            if sub is None:
                label = f"ground{len(leaves)}"
                leaves.append((label,prop(state)))
                return label
            children = [emit(child,path) for child,path in sub]
            j,past,banned,need = state
            args = (f"(cap := fastCap) (accept := accepted catalogue) (table := rows) "
                    f"(left := {66-j}) (point := {j}) (prior := {past}) (banned := {banned}) "
                    f"(code := {past}) (need := {need-1})")
            if len(children)==1:
                proof = f"ForwardCatalogue.classify_blocked {args} (by decide +kernel) {children[0]}"
            else:
                proof = f"ForwardCatalogue.classify_split {args} {children[0]} {children[1]}"
            label=f"join{len(joins)}"
            joins.append((label,prop(state),proof))
            return label
        root = emit(initial,tree)
        names=[]
        for start in range(0,len(leaves),8):
            module = prefix+f"Ground{start//8:03}"
            kernel(module,[data],[f"theorem {tag} : {expr} := by decide +kernel"
                   for tag,expr in leaves[start:start+8]],here)
            names.append(module)
        lines=[f"private theorem {tag} : {expr} := {proof}" for tag,expr,proof in joins]
        lines += [f"theorem checked : ForwardCatalogue.classify (bound {caps[:45]}) (accepted catalogue) rows",
                  f"    22 45 {w} (PrefixCatalogue.bans rows {w} 45) {w} {k} = true := by",
                  "  rw [← funext fastCap_eq]",
                  f"  have bans : PrefixCatalogue.bans rows {w} 45 = {initial[2]} := by decide +kernel",
                  "  rw [bans]", f"  exact {root}"]
        kernel(prefix,names,lines,here)
        return {"k":k,"module":prefix,"nodes":nodes,"ground_lemmas":len(leaves),"joins":len(joins)}

    with ThreadPoolExecutor(max_workers=2) as pool:
        results=list(pool.map(one_size,range(low,14)))
    branches=" ∨ ".join(f"k = {k}" for k in range(low,14))
    lines=[f"theorem original_upper {{s : Nat → Bool}} (free : Free s 90) (origin : mask s 0 45 = {w}) :",
           "    count s 0 90 ≤ 40 := by",
           "  have mid : count s 45 22 ≤ 13 := bound_sound ForwardCap44.all free 45 22 (by decide)",
           "  have last : count s 67 23 ≤ 14 := bound_sound ForwardCap44.all free 67 23 (by decide)",
           "  apply from_classified free origin ForwardCap44.all mid last rows catalogue exception_family",
           "  intro k within needs",
           f"  have size : count (Nat.testBit {w}) 0 45 = {population} := by decide +kernel",
           "  rw [size] at needs",f"  have cases : {branches} := by omega",
           "  rcases cases with "+" | ".join("rfl" for _ in results)]
    lines.extend("  · exact "+r["module"]+".checked" for r in results)
    root=stem+"Complete"
    kernel(root,[r["module"] for r in results],lines)
    receipt={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
             "physical_left":w,"population":population,"geometric_exceptions":len(exception_words),
             "complete_middle_sizes":results,"exit_status":0,"axioms":stock.audit(build,stem+"FinalAudit",[
                ("TailPrefixSearch","Erdos142Interval90.Tail.PrefixSearch.population_from_enumeration"),
                (root,case_namespace+".original_upper")])}
    (build/"original-middle-kernel.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)


if __name__=="__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:4]), int(sys.argv[4]))

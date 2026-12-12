#!/usr/bin/env python3
"""Generate concrete canonical candidates; no Lean acceptance is inferred.

Session sess-20261211-2248-l8f5. All original mathematics/certificate credit
is retained. Every generated trace check must subsequently execute in Lean.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

from extract_and_replay import base_and_units, replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "full-candidate"
STEM = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2"
ROOT_NS = "OMA.R_" + STEM.replace(".", "_")
ROOT_MODULE = "OMAReductions.R_" + STEM.replace(".", "_")
CAP = 512 * 1024
LEAF_BUDGET = 495000
SESSION = "sess-20261211-2248-l8f5"


def identity(path: Path) -> dict:
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def namespace(stem: str) -> str:
    return "OMA.R_" + stem.replace(".", "_")


def module(stem: str) -> str:
    return "OMAReductions.R_" + stem.replace(".", "_")


def attribution() -> str:
    return f"""/-
Canonical certificate packaging by {SESSION}.
Original registered-parent and sixteen-label obstruction authors,
W9061580/W9061629, b95b, 92ea, a639 and every original selection,
classification, solver, resolution and certificate author retain credit.
3823 supplied the semantic bridge; 7759 assembled the original research
case bank. Natural-number trace data is untrusted until every computational
equality below is proved against the genuine imported canonical trace API.
The accompanying source manifest records the original immutable sources and
every deterministic representation change. No external computation is an axiom.
-/
"""


def trace_definitions(case: dict) -> str:
    i = case["index"]
    lines = [f"private def table{i} : Nat → Nat × Nat := fun j =>"]
    for c in case["chunks"]:
        lines.append(f"  if j = {c['index']} then ({c['offsets']}, {c['literals']}) else")
    lines += ["  (0, 0)", ""]
    for k, block in enumerate(case["blocks"]):
        lines += [f"private def block{i}_{k} : List Nat := [", "  " + ",\n  ".join(block) + "]", ""]
    return "\n".join(lines)


def trace_proof(case: dict, indent: str) -> str:
    i = case["index"]
    lines = [f"apply ({ROOT_NS}.refuted_iff_raw {i} _ _ (by rfl) (by rfl)).mp",
             f"have t0 := {ROOT_NS}.trace_start {i} table{i}"]
    k = 9552
    for n, block in enumerate(case["blocks"]):
        lines.append(f"have t{n+1} := {ROOT_NS}.trace_extend {i} {k} table{i} block{i}_{n} t{n} (by decide +kernel)")
        k += len(block)
    lines.append(f"exact {ROOT_NS}.trace_finalize {i} {k-1} table{i} t{len(case['blocks'])} (by decide +kernel)")
    return "\n".join(indent + s for s in lines)


def leaf(stem: str, parent_stem: str, hnum: int, cases: list[dict]) -> str:
    lo, hi = cases[0]["index"], cases[-1]["index"] + 1
    assert [c["index"] for c in cases] == list(range(lo, hi))
    text = f"import {module(parent_stem)}\n\n" + attribution() + "\n"
    text += "\n".join(trace_definitions(c) for c in cases)
    text += ("\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\n"
             f"theorem OMA.solution : {namespace(parent_stem)}.H{hnum} := by\n"
             "  intro i hlo hhi\n")
    if len(cases) == 1:
        text += f"  have eq : i = {lo} := by omega\n  subst i\n"
        text += trace_proof(cases[0], "  ") + "\n"
    else:
        text += "  have alternatives : " + " ∨ ".join(f"i = {i}" for i in range(lo, hi)) + " := by omega\n"
        text += "  rcases alternatives with " + " | ".join("rfl" for _ in cases) + "\n"
        for case in cases:
            block = trace_proof(case, "    ").splitlines()
            text += "  · " + block[0][4:] + "\n" + "\n".join(block[1:]) + "\n"
    return text


def reducer(stem: str, parent_stem: str, hnum: int, parts: list[list[dict]], raw: str, top: bool) -> str:
    ns = namespace(stem)
    ranges = [(p[0]["index"], p[-1]["index"] + 1) for p in parts]
    assert 2 <= len(parts) <= 4
    assert all(a[1] == b[0] for a, b in zip(ranges, ranges[1:]))
    text = f"import {module(parent_stem)}\n\n" + attribution() + f"\nnamespace {ns}\n\n" + raw
    for j, (lo, hi) in enumerate(ranges, 1):
        text += f"\ndef H{j} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i\n"
    text += ("\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\n"
             "theorem main : " + " → ".join(f"H{j}" for j in range(1, len(parts)+1)) +
             f" → {namespace(parent_stem)}.H{hnum} := by\n"
             "  intro " + " ".join(f"h{j}" for j in range(1, len(parts)+1)) + " i ")
    if top and hnum == 1:
        text += "hhi\n  have hlo : 0 ≤ i := Nat.zero_le i\n"
    else:
        text += "hlo hhi\n"
    if top:
        text += (f"  apply ({ROOT_NS}.refuted_iff_raw i packedCopy validWordsCopy (by rfl) (by rfl)).mpr\n")
    text += "  change RawRefuted i\n"
    for j, (_, hi) in enumerate(ranges[:-1], 1):
        text += f"  by_cases bound{j} : i < {hi}\n  · exact h{j} i (by omega) bound{j}\n"
    text += f"  exact h{len(parts)} i (by omega) hhi\n\nend {ns}\n"
    return text


def main() -> None:
    a = ROOT / "packet/residual-support-traces.json"
    b = ROOT / "packet-copy/cases.json"
    first, extra = json.loads(a.read_text())["cases"], json.loads(b.read_text())
    assert identity(a)["sha256"] == "283408364bca59ee9b930306e1beb721189c7d71cc7d33536426ef7dce17c47e"
    assert identity(b)["sha256"] == "647e9800af036fcbded365a8b65392537276a43812df13ccfef35bafd72c4fe8"
    cases = {c["index"]: c for c in first}
    overlap = sorted(set(cases) & {c["index"] for c in extra})
    assert overlap == [60, 63, 905]
    # The original33-copy set gets explicit precedence over three duplicate
    # support proofs; all alternatives retain their own preparation receipt.
    cases.update({c["index"]: c for c in extra})
    assert sorted(cases) == list(range(990))
    base, units = base_and_units()
    checks = [replay(cases[i], base, units[i]) for i in range(990)]
    prototype = next((ROOT / "child/reductions").glob("*.lean")).read_text()
    raw = prototype[prototype.index("/- Exact untrusted reconstruction data"):prototype.index("\ndef H1 : Prop")]
    assert "private def packedCopy" in raw and "private def RawRefuted" in raw
    manifest = {"schema": "e107-full-canonical-packet-candidates-v1", "session": SESSION,
                "status": "UNVERIFIED_LEAN_CANDIDATES", "stock_checked": False,
                "native_lean_checked": False, "root_problem_proved": False,
                "input_data": [{"path": str(p.relative_to(ROOT)), **identity(p)} for p in (a,b)],
                "overlap_policy": {"indices": overlap, "selected": "original Copy33 conversion"},
                "raw_predicate_sha256": hashlib.sha256(raw.encode()).hexdigest(),
                "maximum_submission_bytes": CAP, "files": [], "leaves": [], "case_provenance": [],
                "diagnostic_word_count": sum(c["checked_trace_words"] for c in checks)}
    OUT.mkdir(exist_ok=True)
    # Use a distinct full packet path; the frozen test-chain source remains
    # unchanged. R2 beneath each quadrant is distinct from the sample R1.
    def write(path: str, text: str, kind: str, stem: str, parent: str, hnum: int, indices: list[int]):
        target = OUT / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
        size = target.stat().st_size
        assert size < CAP, (path, size)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", re.sub(r"/-.*?-/", "", text, flags=re.S))
        row = {"path": path, "kind": kind, "module": module(stem) if kind == "reduction" else None,
               "parent_module": module(parent), "target": namespace(parent) + f".H{hnum}",
               "range": [min(indices), max(indices)+1], **identity(target)}
        manifest["files"].append(row)
        return row

    all_leaf_indices = []
    for q, (lo, hi) in enumerate([(0,256),(256,512),(512,768),(768,990)], 1):
        groups = []
        pending = []
        estimate = 2500
        for i in range(lo, hi):
            c = cases[i]
            weight = len(trace_definitions(c).encode()) + len(trace_proof(c, "    ").encode()) + 35
            if pending and estimate + weight >= LEAF_BUDGET:
                groups.append(pending);pending=[];estimate=2500
            assert weight + 2500 < LEAF_BUDGET, (i, weight)
            pending.append(c);estimate += weight
        if pending:groups.append(pending)
        assert 2 <= len(groups) <= 16, (q,len(groups))
        quadrant_stem = STEM + f".H{q}.R2"
        if len(groups) <= 4:
            buckets = [[g] for g in groups]
        else:
            n = min(4, (len(groups)+3)//4)
            sizes = [len(groups)//n + (1 if j<len(groups)%n else 0) for j in range(n)]
            buckets=[];start=0
            for count in sizes:buckets.append(groups[start:start+count]);start+=count
        parts = [[c for g in bucket for c in g] for bucket in buckets]
        write("reductions/"+quadrant_stem+".lean", reducer(quadrant_stem,STEM,q,parts,raw,True),"reduction",quadrant_stem,STEM,q,list(range(lo,hi)))
        for j,bucket in enumerate(buckets,1):
            if len(bucket)==1:
                parent,local_groups=quadrant_stem,[(j,bucket[0])]
            else:
                parent=quadrant_stem+f".H{j}.R1"
                flat=[c for group in bucket for c in group]
                write("reductions/"+parent+".lean",reducer(parent,quadrant_stem,j,bucket,raw,False),"reduction",parent,quadrant_stem,j,[c["index"] for c in flat])
                local_groups=list(enumerate(bucket,1))
            for hnum,group in local_groups:
                stem=parent+f".H{hnum}"
                row=write("proofs/"+stem+".lean",leaf(stem,parent,hnum,group),"proof",stem,parent,hnum,[c["index"] for c in group])
                indices=[c["index"] for c in group]
                manifest["leaves"].append({"path":row["path"],"indices":indices,"trace_words":sum(len(b) for c in group for b in c["blocks"]),"sha256":row["sha256"]})
                all_leaf_indices.extend(indices)
    assert all_leaf_indices == list(range(990))
    root_file=next((ROOT/"interface/candidate/reductions").glob("*.lean"))
    target=OUT/"reductions"/root_file.name;target.parent.mkdir(exist_ok=True);target.write_bytes(root_file.read_bytes())
    manifest["root"]={"path":"reductions/"+root_file.name,**identity(target)}
    manifest["case_provenance"]=[{"index":i,"leaf":next(x["path"] for x in manifest["leaves"] if i in x["indices"]),"provenance":cases[i]["provenance"],"transformations":cases[i]["transformations"],"diagnostic":checks[i]} for i in range(990)]
    path=HERE/"full-packet-manifest.json";path.write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps({"leaves":len(manifest["leaves"]),"reductions_including_root":1+sum(x["kind"]=="reduction" for x in manifest["files"]),"case_count":len(checks),"diagnostic_trace_words":manifest["diagnostic_word_count"],"maximum_file_bytes":max(x["bytes"] for x in manifest["files"]),"source_bytes":sum(x["bytes"] for x in manifest["files"])+identity(target)["bytes"],"manifest":identity(path),"native_lean_checked":False},indent=2))


if __name__ == "__main__":
    main()

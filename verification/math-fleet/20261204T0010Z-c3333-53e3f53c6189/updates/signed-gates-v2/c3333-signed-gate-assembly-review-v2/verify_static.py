#!/usr/bin/env python3
"""Focused one-line repair check; no Lean, network, solver or runtime controls."""
import argparse
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
OLD = "0ca2fd74c7481a1b44dbc01059a00d81d94821e7ba9aa236bd6cace7e8d0adcc"
NEW = "476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db"
RECEIPT = "6e6faefa2cecef689fae2c4e992142c8d33c0a27ca5d927474f7f7df2f88e056"


def sha(f): return hashlib.sha256(Path(f).read_bytes()).hexdigest()


def manifest_check(p):
    m = json.loads((p/"MANIFEST.json").read_text())
    names = set()
    for row in m["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in names
        names.add(row["path"]); f = p/rel
        assert f.is_file() and not f.is_symlink() and f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert {str(f.relative_to(p)) for f in p.rglob("*") if f.is_file()} == names | {"MANIFEST.json"}
    return {"sha256":sha(p/"MANIFEST.json"),"bound_files":len(names),"bound_bytes":sum(r["bytes"] for r in m["files"])}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--check-manifest",action="store_true")
    args=ap.parse_args();p=Path(__file__).resolve().parent;w=p.parent
    old=w/"c3333-signed-gate-assembly-review";name="SignedGateAssembly35Review.lean"
    for f in p.rglob("*.py"):ast.parse(f.read_text(),filename=str(f))
    for f in p.rglob("*.json"):json.loads(f.read_text())
    assert sha(old/name)==OLD and sha(p/name)==NEW and (p/name).stat().st_size==10535
    assert (p/"reference/SignedGateAssembly35Review.v1.lean").read_bytes()==(old/name).read_bytes()
    a=(old/name).read_text();b=(p/name).read_text()
    old_expr="          rest.eval (fun i => literalValue assign (substitution i)))"
    new_expr="          CNF.Clause.eval (fun i => literalValue assign (substitution i)) rest)"
    assert a.count(old_expr)==1 and b==a.replace(old_expr,new_expr)
    spec=importlib.util.spec_from_file_location("signed_repair_policy",w/"hosted-lean-signed-gates-v1/run_hosted.py")
    d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
    inventory=json.loads((old/"STATIC_REVIEW.json").read_text())["theorems"]
    assert d.source_policy(p/name)["declared_theorems"]==inventory and len(inventory)==11
    assert re.findall(r"^#print axioms (.+)$",b,re.M)==re.findall(r"^#print axioms (.+)$",a,re.M)
    assert len(re.findall(r"^#print axioms ",b,re.M))==11
    api=(p/"reference/Std-Sat-CNF-Basic.lean").read_text()
    assert api==(old/"reference/Std-Sat-CNF-Basic.lean").read_text()
    assert "def Clause.eval (a : α → Bool) (c : Clause α) : Bool" in api
    for n in ["concrete-gate.json","concrete-gate.cnf"]:assert (p/n).read_bytes()==(old/n).read_bytes()
    raw=p/"reference/actual-failed-signed-v1-receipt.json"
    assert sha(raw)==RECEIPT and raw.stat().st_size==20622
    r=json.loads(raw.read_text());assert r["helper_check_passed"] is False and r["observed_axiom_report_count"]==43
    assert r["evidence_commit"]=="8f7fbbdefa7b5d1cae2e74b06d4c4b1324b174ef"
    assert r["diagnostic_failed_modules"]==["SignedGateAssembly35Review"] and r["diagnostic_skipped_modules"]==[]
    assert r["diagnostic_audit_scope"]=="successful_modules_only" and r["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows=r["compile_ledger"]["modules"];assert len(rows)==5 and all(row["kernel_compile_success"] is True for row in rows[:4])
    errors=rows[-1]["compiler_errors"]
    assert rows[-1]["source_sha256"]==OLD and rows[-1]["kernel_compile_success"] is False
    assert len(errors)==1 and errors[0]["pos"]["line"]==59 and "List.eval" in errors[0]["data"]
    assert r["missing_axiom_reports"]==sorted(inventory)
    prov=json.loads((p/"source-provenance.json").read_text())
    for name,row in prov["packet_inputs"].items():
        f=p/name;assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    for row in prov["protected_workspace_files"]:
        f=w/row["path"];assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert manifest_check(old)["sha256"]=="3803ec34272fdc7500ed983cd6228b1b39faf062eaf2d8ee2de5e61a41461530"
    result={"status":"SIGNED_V2_ONE_LINE_REPAIR_STATIC_PASS_UNCOMPILED","source_sha256":NEW,"source_bytes":10535,
            "theorems":inventory,"theorem_count":11,"axiom_print_count":11,
            "exact_one_line_change":True,"unchanged_statements_definitions_literals":True,
            "genuine_failure_receipt_sha256":RECEIPT,"one_actual_error_bound":True,
            "manifest_checked":manifest_check(p) if args.check_manifest else None,
            "lean_executed":False,"kernel_checked":False,"network_requests":0,"controls_rerun":False,
            "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()

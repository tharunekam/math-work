#!/usr/bin/env python3
"""Check only fast q7841 slices with compiler and owned-process memory limits."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys


WORKER="research/math-fleet/workers/w35/"
ROOT=WORKER+"q7841-prefetched-diagnostic/"
WORKFLOW=".github/workflows/math-fleet-w35-q7841-prefetched-diagnostic.yml"
FULL_SOURCE="834feefce7ccc30d140a85096ad0feee849f040da9b6704573fea577dae2f9da"
SHARED={"helper_verify.py":"6edcc71c6024893495dca7c4599d4cc9391a01bde3f438c049414a682f156765",
        "verify.py":"88cf2d8c64145eb7e2a767fc723ef441c5913c9a13af4f5bd4e8bd590c73c403"}
MODULE="OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1"
BATCHED_SOURCE="94852c9c8f0a7dd4ebfb2b0879fcf3b75ea9b280404884c936df54097945fc01"
STAGES=("V51_fast","V51_batched","S01_fast")


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def restore_generated_configuration(V,formal,results):
    """Restore only our recorded generated lakefile, retaining compiled caches."""
    changed=V.git(formal,"diff","--name-only","HEAD","--").splitlines()
    if not changed:
        return
    V.require(changed==["lakefile.toml"],"unexpected tracked runtime changes; refusing cleanup")
    configuration=results/"configured-lakefile.toml"
    V.require(configuration.exists() and (formal/"lakefile.toml").read_bytes()==configuration.read_bytes(),
              "runtime configuration differs from this stage's recorded generated file")
    V.require(V.git(formal,"rev-parse","HEAD")==V.FORMAL,"runtime revision changed before cleanup")
    original=subprocess.check_output(["git","-C",str(formal),"show",V.FORMAL+":lakefile.toml"])
    before=V.sha256((formal/"lakefile.toml").read_bytes())
    (formal/"lakefile.toml").write_bytes(original)
    V.require(not V.git(formal,"diff","--name-only","HEAD","--"),"runtime cleanup did not restore clean tracked state")
    V.write_json(results/"runtime-configuration-restored.json",{
        "path":"lakefile.toml","formal_commit":V.FORMAL,
        "generated_sha256":before,"restored_sha256":V.sha256(original),
        "method":"restore only exact recorded generated configuration from pinned Git blob",
        "compiled_caches_retained":True})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("evidence","checker","formal","results","shared-dir"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--stage",choices=STAGES,required=True)
    args=parser.parse_args()
    evidence,checker,formal,results,shared=[p.resolve() for p in
        (args.evidence,args.checker,args.formal,args.results,args.shared_dir)]
    results.mkdir(parents=True,exist_ok=True)
    assert shared==evidence/(WORKER+"hosted"),"shared engine path is outside the exact worker layout"
    for filename,expected in SHARED.items():
        assert hashlib.sha256((shared/filename).read_bytes()).hexdigest()==expected,"shared engine changed"
    H=load("w35_diagnostic_shared_helper",shared/"helper_verify.py")
    V=H.V
    telemetry=load("w35_diagnostic_telemetry",Path(__file__).with_name("telemetry.py"))
    signature_path=V.safe_file(evidence,ROOT+"signatures.json")
    signatures=V.read_json(signature_path)

    def validate(packet):
        V.require(packet.get("scope")=="q7841_prefetched_diagnostic_only" and packet.get("schema_version")==1,
                  "wrong diagnostic manifest")
        V.require(all(packet.get(k) is False for k in ("official_checked","target_complete","full_q7841_checked")),
                  "diagnostic packet must not claim full checking")
        V.require(packet["full_source_sha256"]==FULL_SOURCE,"different frozen full source")
        V.require(packet["batched_full_source_sha256"]==BATCHED_SOURCE,"different reviewed batched source")
        V.require(packet["checker_commit"]==V.CHECKER and packet["formal_commit"]==V.FORMAL,"different source pins")
        V.require(packet["shared_engine_sha256"]==SHARED,"different shared engine hashes")
        V.require(packet["compile_timeout_seconds"]==300,"unexpected diagnostic compile ceiling")
        V.require(packet.get("resource_policy")==telemetry.RESOURCE_POLICY,
                  "manifest differs from the declared resource policy")
        V.require(V.sha256(signature_path.read_bytes())==packet["signatures_sha256"],"fixed type guard hash mismatch")
        V.require([item["name"] for item in packet["stages"]]==list(STAGES),"wrong initial diagnostic stages")
        selected=next(item for item in packet["stages"] if item["name"]==args.stage)
        V.require(selected["source"]==ROOT+"sources/"+args.stage+".lean","unexpected slice source path")
        V.require(selected["required_module"]==MODULE,"wrong canonical ancestor")
        V.require(all(name in signatures for name in selected["declarations"]),"missing exact type guard")
        return [selected]

    def inspect(source,item):
        V.require(len(source.encode())==item["bytes"],"slice size differs from the frozen manifest")
        module,declarations=H.inspect_theorem_source(source)
        V.require(module==MODULE and declarations==item["declarations"],"slice identity differs")
        return module,declarations

    def stage(source,item):
        guards="\n".join("example : "+signatures[name]+" :=\n  @_root_."+name+"\n"
                         for name in item["declarations"])
        return H.append_axiom_audit(source.rstrip()+"\n\n"+guards,item["declarations"])

    profile={"kind":"prefetched_diagnostic","collection":"prefetched_diagnostic_slices","scope":"q7841_prefetched_diagnostic_only",
             "identity_key":"name","manifest":ROOT+"manifest.json","workflow":WORKFLOW,
             "extra_tools":[ROOT+"run.py",ROOT+"telemetry.py",ROOT+"signatures.json",ROOT+"origin.json",ROOT+"warmup.py",
                            ROOT+"canonical-cache.json",ROOT+"canonical-cache.tar.gz"],
             "validate":validate,"inspect":inspect,"stage":stage}
    meter=telemetry.Instrumentation(V.invoke,results,compile_seconds=300,compile_prefix="prefetched_diagnostic-")
    V.invoke=meter
    meter.install_signal_receipts()
    original_argv=sys.argv
    code=1
    try:
        sys.argv=[str(Path(__file__)),"--evidence",str(evidence),"--checker",str(checker),
                  "--formal",str(formal),"--results",str(results),"--manifest",ROOT+"manifest.json"]
        code=H.main(profile)
        restore_generated_configuration(V,formal,results)
        outcome=V.read_json(results/"result.json")
        V.write_json(results/"diagnostic-stage.json",{
            "stage":args.stage,"status":"SLICE_CHECKED" if code==0 else "UNVERIFIED",
            "engine_exit_code":code,"engine_status":outcome["status"],
            "official_checked":False,"target_complete":False,"full_q7841_checked":False,
            "compile_timeout_seconds":300,"resource_policy":telemetry.RESOURCE_POLICY,
            "recorded_at":datetime.now(timezone.utc).isoformat()})
    finally:
        sys.argv=original_argv
        meter.restore_signal_handlers()
        rows=[V.sha256(p.read_bytes())+"  "+p.relative_to(results).as_posix()
              for p in sorted(results.rglob("*")) if p.is_file() and p.name!="SHA256SUMS"]
        (results/"SHA256SUMS").write_text("\n".join(rows)+"\n")
    return code


if __name__=="__main__":
    raise SystemExit(main())

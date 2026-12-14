#!/usr/bin/env python3
"""Generate exact segmented H3 proof candidates from a completed diagnostic.

The trace is untrusted data. Only later strict Lean source compilation,
independent native kernel replay, literal contracts and recursive axiom checks
can establish the original row. This script performs no Lean or git operation.
"""
from __future__ import annotations
import argparse,hashlib,json,re,shutil
from pathlib import Path

SESSION="sess-20261214-0600-9a73"
TEMPLATE_NONIMPORT_SHA256="efee46424bf424a633ec9205359042ef83a4bfc628d8b774e40f9ca729f5a847"
FOUNDATION_PINS=[
("PureNumericDefault","PureNumericDefault.lean","a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"),
("lemmas.H3ResidualF2f3.Composition","lemmas/H3ResidualF2f3/Composition.lean","ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b"),
("lemmas.H3SegmentedF2f3.Adapter","lemmas/H3SegmentedF2f3/Adapter.lean","3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f"),
("lemmas.E1052Session9a73.Frontier","lemmas/E1052Session9a73/Frontier.lean","da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4"),
]
def sha(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def write(path,text):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(text)
def jwrite(path,obj):write(path,json.dumps(obj,indent=2,sort_keys=True)+"\n")
def pathlit(path):
    if path is None:return "none"
    assert len(path)<=55 and all(len(p)==2 and all(type(x) is int for x in p) and 0<=p[0]<=8 and p[1]>=0 for p in path)
    return "some ["+",".join(f"({a},{i})" for a,i in path)+"]"

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build",type=Path,default=Path(__file__).resolve().parents[6])
    parser.add_argument("--repo",type=Path)
    parser.add_argument("--numeric-source",type=Path)
    parser.add_argument("--numeric-repo-path",default="verification/erdos1052/session-9a73/row692/inputs/PureNumericDefault.lean")
    args=parser.parse_args()
    build=args.build.resolve();workspace=build.parent;packet=build/"packet"
    repo=(args.repo or workspace/"math-work").resolve()
    numeric=(args.numeric_source or workspace/"e1052-build/PureNumericDefault.lean").resolve()
    identity=json.loads((build/"inputs/identity.json").read_text())
    row=int(identity["row"]);base=int(identity["base"]);mode=identity["mode"]
    index=int(identity["original_index"]);encoded=int(identity["encoded_actions"])
    cut_exp=int(identity["cut_exponent"]);claim=identity["claim_commit"];cert=identity["certificate"]
    assert mode in {"ordinary","sixHoles"}
    rowtable,celltable=("ordinaryRows","ordinaryCells") if mode=="ordinary" else ("sixHoleRows","sixHolesCells")
    namespace=f"E1052Session9a73.Row{row}"
    rowdir=packet/f"lemmas/E1052Session9a73/Row{row}"
    verify=packet/f"verification/erdos1052/session-9a73/row{row}"
    verify.mkdir(parents=True,exist_ok=True)
    header_name=Path(identity["source_path"]).name
    original=build/"inputs"/("Original"+header_name)
    header=original.read_bytes()
    assert sha(header)==identity["source_sha256"] and blob(header)==identity["source_blob"]
    assert sha(cert.encode())==identity["certificate_sha256"]
    assert len(cert.encode())==identity["certificate_ascii_bytes"] and int(cert,16)%128==cut_exp
    assert header.decode().count(cert)==2
    assert f"{rowtable}[{index}]?" in header.decode() and f"{celltable}[{index}]?" in header.decode()
    assert f"test .{mode} {base} {cert} = true" in header.decode()
    shutil.copyfile(original,verify/"inputs"/header_name)
    shutil.copyfile(build/"inputs/identity.json",verify/"inputs/identity.json")
    compact=json.loads((build/"diagnostics/compact-paths.json").read_text())
    assert compact["packet_index"]==row
    points=compact["checkpoints"];offsets=[p["actions"] for p in points]
    trace=[json.loads(line) for line in (build/"diagnostics/trace-00000.stdout.jsonl").read_text().splitlines()]
    head=trace[0];end=trace[-1]
    assert (head["packet_index"],head["mode"],head["base"],head["original_index"])==(row,mode,base,index)
    assert end["kind"]=="terminal" and end["remaining_code"]==0
    terminal=end["consumed_actions"];count=len(points)-1
    assert terminal>=encoded and offsets==list(range(0,terminal,32))+[terminal]
    assert points[0]["path"]==[] and points[-1]["path"] is None
    assert points[0]["pending_count"]==1 and points[-1]["pending_count"]==0
    checks=[r for r in trace if r.get("kind")=="checkpoint"]
    assert len(checks)==len(points)
    assert all(r["diagnostic_rebuild_equal"] and r["diagnostic_code_quotient_equal"] for r in checks)
    assert count==(terminal+31)//32
    def info(path,module=None,stage_path=None):
        data=path.read_bytes()
        result={"repo_path":str(path.relative_to(packet)),"local_path":str(path),
          "bytes":len(data),"sha256":sha(data),"git_blob":blob(data)}
        if module:
            result.update(module=module,stage_path=stage_path or str(path.relative_to(packet)),
              imports=re.findall(r"^import (.+)$",data.decode(),re.M))
        return result
    cp=f"""import lemmas.E1052Session9a73.Frontier

/- Exact original row{row} constants. Session {SESSION}.
Paths are candidate data; each original segment is proved separately. -/

namespace {namespace}

def cell : Nat := {cert}
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig {base} 53 .{mode}).tailCap
      (WitegDyadicFast.fastTable {base} 53 cut))
    (WitegForest.makeConfig {base} 53 .{mode}) root path code

"""
    cp+="\n".join(f"def path{i:03d} : Option E1052Session9a73.Path := {pathlit(p['path'])}" for i,p in enumerate(points))
    cp+=f"\n\nend {namespace}\n"
    write(rowdir/"Checkpoints.lean",cp)
    bodies=[];segments=[]
    for i,(a,b) in enumerate(zip(offsets,offsets[1:])):
        assert 0<b-a<=32
        body=f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked{i:03d} :
  checkCachedFrontierSegment WitegSingleExceptions.filter {base} 53 .{mode} cut {b-a} root
    path{i:03d} (codeAt {a}) path{i+1:03d} (codeAt {b}) = true := by decide +kernel

theorem transition{i:03d} :
    R path{i:03d} (codeAt {a}) = R path{i+1:03d} (codeAt {b}) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter {base} 53 .{mode} cut {b-a} root
    path{i:03d} (codeAt {a}) path{i+1:03d} (codeAt {b}) checked{i:03d}
"""
        bodies.append(body)
        text=f"import lemmas.E1052Session9a73.Row{row}.Checkpoints\n\nnamespace {namespace}\n\n"+body+f"\nend {namespace}\n"
        path=rowdir/f"Segment{i:03d}.lean";write(path,text)
        entry=info(path,f"lemmas.E1052Session9a73.Row{row}."+path.stem)
        entry.update(index=i,segments=[i],start_action=a,end_action=b,fuel=b-a,body_sha256=sha(body.encode()))
        segments.append(entry)
    batches=[]
    for k,first in enumerate(range(0,count,8)):
        indices=list(range(first,min(count,first+8)))
        text=f"import lemmas.E1052Session9a73.Row{row}.Checkpoints\n\nnamespace {namespace}\n\n"
        text+="\n".join(bodies[i] for i in indices)+f"\nend {namespace}\n"
        path=rowdir/f"Batch{k:03d}.lean";write(path,text)
        entry=info(path,f"lemmas.E1052Session9a73.Row{row}."+path.stem)
        entry.update(segments=indices,segment_body_sha256={str(i):sha(bodies[i].encode()) for i in indices})
        batches.append(entry)
    assert [i for b in batches for i in b["segments"]]==list(range(count))
    template=(repo/"lemmas/E1052Session9a73/Row841/Final.lean").read_text()
    nonimport="\n".join(line for line in template.split("\n") if not line.startswith("import "))
    assert sha(nonimport.encode())==TEMPLATE_NONIMPORT_SHA256
    final=nonimport.replace("Row841",f"Row{row}").replace("row841",f"row{row}").replace("10321",str(base))
    final=final.replace("all 120 original-decoder transitions",f"all {count} original-decoder transitions")
    final=final.replace("the four zero opcodes after the 3833",f"{terminal-encoded} zero opcodes after the {encoded}")
    final=final.replace("3837",str(terminal)).replace("path120",f"path{count:03d}")
    final=final.replace("sixHoleRows[32]",f"{rowtable}[{index}]").replace("sixHolesCells[32]",f"{celltable}[{index}]")
    if mode=="ordinary":
        final=final.replace(".sixHoles",".ordinary").replace("six-hole row","ordinary row").replace("CellSixHoles","CellOrdinary")
    start=final.index("  calc\n",final.index("theorem complete_frontier"))
    endpos=final.index("\n\n/-- The chain",start)
    chain="  calc\n"
    for i,(a,b) in enumerate(zip(offsets,offsets[1:])):
        lhs="R path000 (codeAt 0)" if i==0 else "_"
        chain+=f"    {lhs} = R path{i+1:03d} (codeAt {b}) := transition{i:03d}\n"
    final=final[:start]+chain.rstrip("\n")+final[endpos:]
    imports=[f"lemmas.E1052Session9a73.Row{row}.Checkpoints"]+[b["module"] for b in batches]
    final="".join("import "+m+"\n" for m in imports)+final
    assert "Row841" not in final and "10321" not in final and "3837" not in final
    assert re.findall(r":= transition(\d+)",final)==[f"{i:03d}" for i in range(count)]
    write(rowdir/"Final.lean",final)
    def original_contract(name):
        return re.search(r"theorem "+name+r"\s*:\s*(.*?)\s*:=",header.decode(),re.S).group(1)
    audit=f"""import lemmas.E1052Session9a73.Row{row}.Final

/- Exact original row contracts. All three types are copied from the immutable
original header; no successful diagnostic substitutes for a compiled proof. -/

namespace {namespace}Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : {original_contract('position')} := by
  simpa only [{namespace}.cell] using {namespace}.position

theorem exact_original_test : {original_contract('accepted')} := by
  simpa only [{namespace}.cell] using {namespace}.accepted

theorem exact_original_closure : {original_contract('closed')} :=
  @{namespace}.closed

end {namespace}Audit

"""
    names=["position","configuration_valid","base_positive","cutoff_gt_four","denominator_positive","initial_code","terminal_code","complete_frontier","residual_closed","accepted","closed"]
    literal_targets=[namespace+"."+n for n in names]+[namespace+"Audit."+n for n in ["exact_original_position","exact_original_test","exact_original_closure"]]
    audit+="\n".join("#print axioms "+n for n in literal_targets)+"\n"
    audit_module=f"FinalAudit{row}9a73";named_module=f"FullNamedAudit{row}9a73"
    write(verify/(audit_module+".lean"),audit)
    targets=[namespace+"."+p+f"{i:03d}" for i in range(count) for p in ["checked","transition"]]+literal_targets
    named=f"import {audit_module}\n\n/- Recursive axiom audit of every exact row{row} segment and original contract. -/\n\n"
    named+="\n".join("#print axioms "+name for name in targets)+"\n"
    write(verify/(named_module+".lean"),named)
    diag=verify/"diagnostics";diag.mkdir(exist_ok=True)
    for name in ["experiment.json","input-binding.json","compact-paths.json","compact-size.json","compile-generator.receipt.json","compile-generator.stdout.jsonl","compile-generator.stderr.txt","trace-00000.receipt.json","trace-00000.stdout.jsonl","trace-00000.stderr.txt","TraceFrom0.lean"]:
        shutil.copyfile(build/"diagnostics"/name,diag/name)
    foundation=[]
    for module,stage_path,expected in FOUNDATION_PINS:
        source=numeric if module=="PureNumericDefault" else repo/stage_path
        data=source.read_bytes();assert sha(data)==expected
        repo_path=args.numeric_repo_path if module=="PureNumericDefault" else stage_path
        foundation.append({"module":module,"local_path":str(source),"repo_path":repo_path,"stage_path":stage_path,
          "bytes":len(data),"sha256":sha(data),"git_blob":blob(data),"imports":re.findall(r"^import (.+)$",data.decode(),re.M),
          "local_olean_sha256_after_trace":sha(source.with_suffix(".olean").read_bytes())})
    checkpoint_info=info(rowdir/"Checkpoints.lean",f"lemmas.E1052Session9a73.Row{row}.Checkpoints")
    final_info=info(rowdir/"Final.lean",f"lemmas.E1052Session9a73.Row{row}.Final")
    literal_info=info(verify/(audit_module+".lean"),audit_module,audit_module+".lean")
    literal_info["axiom_targets"]=literal_targets
    named_info=info(verify/(named_module+".lean"),named_module,named_module+".lean")
    named_info["axiom_targets"]=targets
    selected=[*foundation,checkpoint_info,*batches,final_info,literal_info,named_info]
    manifest={"schema_version":f"e1052.row{row}.source-packet.v1","session_id":SESSION,"claim_commit":claim,
      "scope":identity["scope"],"status":"UNCOMPILED_PROOF_CANDIDATE_DIAGNOSTIC_ONLY",
      "target":{"packet_index":row,"mode":mode,"base":base,"original_index":index,"exponent":53,"cut_exponent":cut_exp,
        "certificate":cert,"certificate_sha256":sha(cert.encode()),"encoded_actions":encoded,"terminal_actions":terminal,
        "trailing_zero_actions":terminal-encoded,"segment_count":count,"checkpoint_offsets":offsets},
      "original_header":{"repo_path":identity["source_path"],"source_commit":identity["source_commit"],"git_blob":identity["source_blob"],
        "bytes":len(header),"sha256":sha(header),"owned_copy":str((verify/"inputs"/header_name).relative_to(packet))},
      "original_manifest":{"source_commit":identity["source_commit"],"git_blob":"495b38b277d8e9a0689fa1be8b8db3977455877b",
        "sha256":"bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04"},
      "trace":{"proof_status":"untrusted_diagnostic_only","compact_paths_sha256":sha((diag/"compact-paths.json").read_bytes()),
        "raw_stdout_sha256":sha((diag/"trace-00000.stdout.jsonl").read_bytes()),"receipt_sha256":sha((diag/"trace-00000.receipt.json").read_bytes()),
        "all_full_frontier_reconstruction_checks":True,"all_code_quotient_checks":True,"terminal_pending":0,"terminal_code":0},
      "toolchain":{"lean_version":"4.33.1","lean_commit":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"},
      "local_diagnostic_policy":{"threads":1,"command_seconds":300,"heap_mib":2200,"rss_acceptance_limit_mib":2200,
        "rss_measurement":"per-child wait4 rusage","native_diagnostic_is_proof":False},
      "allowed_axioms":["propext","Classical.choice","Quot.sound"],"foundation":foundation,"checkpoints":checkpoint_info,
      "original_segments":segments,"selected_batches":batches,"final":final_info,"literal_audit":literal_info,"named_audit":named_info,
      "selected_module_order":[x["module"] for x in selected],"selected_source_bytes":sum(x["bytes"] for x in selected),
      "axiom_target_count":len(targets),"final_symbolic_template_nonimport_sha256":TEMPLATE_NONIMPORT_SHA256,
      f"original_row_{row}_proved":False,"whole_H3_proved":False}
    for entry in [checkpoint_info,*segments,*batches,final_info,literal_info,named_info]:
        text=Path(entry["local_path"]).read_text()
        assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b",re.sub(r"/-.*?-/", "",text,flags=re.S))
    assert manifest["selected_source_bytes"]<512*1024
    for original_name,new_name in [("position","exact_original_position"),("accepted","exact_original_test"),("closed","exact_original_closure")]:
        restored=re.search(r"theorem "+new_name+r"\s*:\s*(.*?)\s*:=",audit,re.S).group(1)
        assert " ".join(original_contract(original_name).split())==" ".join(restored.split())
    jwrite(verify/"source-packet.json",manifest);jwrite(build/"source-packet.json",manifest)
    print(json.dumps({"packet_root":str(packet),"manifest":str(verify/"source-packet.json"),
      "manifest_sha256":sha((verify/"source-packet.json").read_bytes()),"segments":count,
      "batches":[b["segments"] for b in batches],"terminal_actions":terminal,"selected_source_bytes":manifest["selected_source_bytes"],
      "selected_modules":len(selected),"axiom_targets":len(targets),"packet_bytes":sum(p.stat().st_size for p in packet.rglob("*") if p.is_file())},sort_keys=True))

if __name__=="__main__":main()

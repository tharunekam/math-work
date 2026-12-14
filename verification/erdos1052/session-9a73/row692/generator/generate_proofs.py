#!/usr/bin/env python3
"""Synthesize exact row692 proof sources from untrusted compact checkpoints.

This writes candidate Lean proofs and contracts; no successful diagnostic is
treated as a proof. The hosted strict source/native/axiom gates remain required.
"""
from __future__ import annotations
from pathlib import Path
import hashlib,json,re,shutil

ROOT=Path("/workspace/scratch/8689b715cd6a")
BUILD=ROOT/"row692-9a73-build"
PACKET=BUILD/"packet"
VERIFY=PACKET/"verification/erdos1052/session-9a73/row692"
ROW=PACKET/"lemmas/E1052Session9a73/Row692"
SESSION="sess-20261214-0600-9a73"
CLAIM="45c36fdea1db2a0d8ab7d5620403ad25d654caf4"
NAMESPACE="E1052Session9a73.Row692"
sha=lambda b:hashlib.sha256(b).hexdigest()
gitblob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def write(path,text):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(text)
def jwrite(path,obj):write(path,json.dumps(obj,indent=2,sort_keys=True)+"\n")
def info(path,module=None,stage_path=None):
    data=path.read_bytes()
    result={"repo_path":str(path.relative_to(PACKET)),"local_path":str(path),
      "bytes":len(data),"sha256":sha(data),"git_blob":gitblob(data)}
    if module: result.update(module=module,stage_path=stage_path or str(path.relative_to(PACKET)),
      imports=re.findall(r"^import (.+)$",data.decode(),re.M))
    return result
identity=json.loads((BUILD/"inputs/identity.json").read_text())
cert=identity["certificate"]
header=(BUILD/"inputs/OriginalCellSixHoles17041.lean").read_bytes()
assert sha(header)==identity["source_sha256"] and gitblob(header)==identity["source_blob"]
assert sha(cert.encode())==identity["certificate_sha256"] and len(cert.encode())==269
assert header.decode().count(cert)==2 and int(cert,16)%128==59
compact=json.loads((BUILD/"diagnostics/compact-paths.json").read_text())
points=compact["checkpoints"]
offsets=[p["actions"] for p in points]
assert offsets==list(range(0,705,32))+[732]
assert points[0]["path"]==[] and points[-1]["path"] is None
assert points[0]["pending_count"]==1 and points[-1]["pending_count"]==0
trace_rows=[json.loads(line) for line in (BUILD/"diagnostics/trace-00000.stdout.jsonl").read_text().splitlines()]
assert trace_rows[-1]=={"kind":"terminal","consumed_actions":732,"remaining_code":0,"proof_status":"untrusted"}
for r in trace_rows:
    if r.get("kind")=="checkpoint":
        assert r["diagnostic_rebuild_equal"] and r["diagnostic_code_quotient_equal"]
count=len(points)-1
assert count==23
def pathlit(p):
    if p is None:return "none"
    assert len(p)<=55 and all(len(x)==2 and 0<=x[0]<=8 and x[1]>=0 for x in p)
    return "some ["+",".join("("+str(a)+","+str(i)+")" for a,i in p)+"]"
checkpoints="""import lemmas.E1052Session9a73.Frontier

/- Exact original row692 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row692

def cell : Nat := CERT
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 17041 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 17041 53 cut))
    (WitegForest.makeConfig 17041 53 .sixHoles) root path code

""".replace("CERT",cert)
checkpoints+="\n".join(f"def path{i:03d} : Option E1052Session9a73.Path := {pathlit(p['path'])}" for i,p in enumerate(points))
checkpoints+="\n\nend "+NAMESPACE+"\n"
write(ROW/"Checkpoints.lean",checkpoints)
bodies=[]
segments=[]
for i,(a,b) in enumerate(zip(offsets,offsets[1:])):
    assert 0<b-a<=32
    body=f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked{i:03d} :
  checkCachedFrontierSegment WitegSingleExceptions.filter 17041 53 .sixHoles cut {b-a} root
    path{i:03d} (codeAt {a}) path{i+1:03d} (codeAt {b}) = true := by decide +kernel

theorem transition{i:03d} :
    R path{i:03d} (codeAt {a}) = R path{i+1:03d} (codeAt {b}) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 17041 53 .sixHoles cut {b-a} root
    path{i:03d} (codeAt {a}) path{i+1:03d} (codeAt {b}) checked{i:03d}
"""
    bodies.append(body)
    text=f"import lemmas.E1052Session9a73.Row692.Checkpoints\n\nnamespace {NAMESPACE}\n\n"+body+f"\nend {NAMESPACE}\n"
    path=ROW/f"Segment{i:03d}.lean"
    write(path,text)
    entry=info(path,"lemmas.E1052Session9a73.Row692."+path.stem)
    entry.update(index=i,segments=[i],start_action=a,end_action=b,fuel=b-a,body_sha256=sha(body.encode()))
    segments.append(entry)
batches=[]
for k,first in enumerate(range(0,count,8)):
    indices=list(range(first,min(count,first+8)))
    text=f"import lemmas.E1052Session9a73.Row692.Checkpoints\n\nnamespace {NAMESPACE}\n\n"
    text+="\n".join(bodies[i] for i in indices)
    text+=f"\nend {NAMESPACE}\n"
    path=ROW/f"Batch{k:03d}.lean"
    write(path,text)
    entry=info(path,"lemmas.E1052Session9a73.Row692."+path.stem)
    entry.update(segments=indices,segment_body_sha256={str(i):sha(bodies[i].encode()) for i in indices})
    batches.append(entry)
assert [i for b in batches for i in b["segments"]]==list(range(count))
template=(ROOT/"math-work/lemmas/E1052Session9a73/Row841/Final.lean").read_text()
nonimport="\n".join(line for line in template.split("\n") if not line.startswith("import "))
assert sha(nonimport.encode())=="efee46424bf424a633ec9205359042ef83a4bfc628d8b774e40f9ca729f5a847"
final=nonimport.replace("Row841","Row692").replace("row841","row692").replace("10321","17041")
final=final.replace("all 120 original-decoder transitions", "all 23 original-decoder transitions")
final=final.replace("the four zero opcodes after the 3833", "the three zero opcodes after the 729")
final=final.replace("sixHoleRows[32]","sixHoleRows[54]").replace("sixHolesCells[32]","sixHolesCells[54]")
final=final.replace("3837","732").replace("path120","path023")
start=final.index("  calc\n",final.index("theorem complete_frontier"))
end=final.index("\n\n/-- The chain",start)
chain="  calc\n"
for i,(a,b) in enumerate(zip(offsets,offsets[1:])):
    lhs=f"R path000 (codeAt 0)" if i==0 else "_"
    chain+=f"    {lhs} = R path{i+1:03d} (codeAt {b}) := transition{i:03d}\n"
final=final[:start]+chain.rstrip("\n")+final[end:]
imports=["lemmas.E1052Session9a73.Row692.Checkpoints"]+[x["module"] for x in batches]
final="".join("import "+m+"\n" for m in imports)+final
assert "Row841" not in final and "10321" not in final and "3837" not in final
assert re.findall(r":= transition(\d+)",final)==[f"{i:03d}" for i in range(count)]
write(ROW/"Final.lean",final)
audit=(BUILD/"templates/FinalAudit841.lean").read_text()
audit=re.sub(r"0x[0-9a-f]+",cert,audit)
audit=audit.replace("Row841","Row692").replace("10321","17041")
audit=audit.replace("sixHoleRows[32]","sixHoleRows[54]").replace("sixHolesCells[32]","sixHolesCells[54]")
write(VERIFY/"FinalAudit6929a73.lean",audit)
base_targets=["position","configuration_valid","base_positive","cutoff_gt_four","denominator_positive","initial_code","terminal_code","complete_frontier","residual_closed","accepted","closed"]
axioms=[NAMESPACE+"."+prefix+f"{i:03d}" for i in range(count) for prefix in ["checked","transition"]]
axioms += [NAMESPACE+"."+name for name in base_targets]
axioms += [NAMESPACE+"Audit."+name for name in ["exact_original_position","exact_original_test","exact_original_closure"]]
named="import FinalAudit6929a73\n\n/- Recursive axiom audit of every exact row692 segment and original contract. -/\n\n"
named+="\n".join("#print axioms "+name for name in axioms)+"\n"
write(VERIFY/"FullNamedAudit6929a73.lean",named)
diag=VERIFY/"diagnostics"
diag.mkdir(exist_ok=True)
for name in ["experiment.json","input-binding.json","compact-paths.json","compact-size.json","compile-generator.receipt.json","compile-generator.stdout.jsonl","compile-generator.stderr.txt","trace-00000.receipt.json","trace-00000.stdout.jsonl","trace-00000.stderr.txt","TraceFrom0.lean"]:
    shutil.copyfile(BUILD/"diagnostics"/name,diag/name)
deps=[
("PureNumericDefault",ROOT/"e1052-build/PureNumericDefault.lean","PureNumericDefault.lean","a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"),
("lemmas.H3ResidualF2f3.Composition",ROOT/"math-work/lemmas/H3ResidualF2f3/Composition.lean","lemmas/H3ResidualF2f3/Composition.lean","ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b"),
("lemmas.H3SegmentedF2f3.Adapter",ROOT/"math-work/lemmas/H3SegmentedF2f3/Adapter.lean","lemmas/H3SegmentedF2f3/Adapter.lean","3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f"),
("lemmas.E1052Session9a73.Frontier",ROOT/"math-work/lemmas/E1052Session9a73/Frontier.lean","lemmas/E1052Session9a73/Frontier.lean","da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4"),
]
foundations=[]
for module,source,stage_path,expected in deps:
    data=source.read_bytes()
    assert sha(data)==expected
    # The numeric source is staged under the owned prefix. Other proved generic
    # dependencies stay read-only at their existing repository paths.
    if module=="PureNumericDefault":
        dest=VERIFY/"inputs/PureNumericDefault.lean"
        shutil.copyfile(source,dest)
        repo_path=str(dest.relative_to(PACKET))
    else:repo_path=stage_path
    object_path=source.with_suffix(".olean")
    foundations.append({"module":module,"local_path":str(source),"repo_path":repo_path,"stage_path":stage_path,
      "bytes":len(data),"sha256":sha(data),"git_blob":gitblob(data),
      "imports":re.findall(r"^import (.+)$",data.decode(),re.M),
      "local_olean_sha256_after_trace":sha(object_path.read_bytes())})
checkpoint_info=info(ROW/"Checkpoints.lean","lemmas.E1052Session9a73.Row692.Checkpoints")
final_info=info(ROW/"Final.lean","lemmas.E1052Session9a73.Row692.Final")
literal_info=info(VERIFY/"FinalAudit6929a73.lean","FinalAudit6929a73","FinalAudit6929a73.lean")
literal_info["axiom_targets"]=[NAMESPACE+"."+x for x in base_targets]+[NAMESPACE+"Audit."+x for x in ["exact_original_position","exact_original_test","exact_original_closure"]]
named_info=info(VERIFY/"FullNamedAudit6929a73.lean","FullNamedAudit6929a73","FullNamedAudit6929a73.lean")
named_info["axiom_targets"]=axioms
selected=[*foundations,checkpoint_info,*batches,final_info,literal_info,named_info]
manifest={
"schema_version":"e1052.row692.source-packet.v1","session_id":SESSION,"claim_commit":CLAIM,
"scope":"h3_row692_sixHoles17041_compact_9a73","status":"UNCOMPILED_PROOF_CANDIDATE_DIAGNOSTIC_ONLY",
"target":{"packet_index":692,"mode":"sixHoles","base":17041,"original_index":54,"exponent":53,"cut_exponent":59,
"certificate":cert,"certificate_sha256":sha(cert.encode()),"encoded_actions":729,"terminal_actions":732,"trailing_zero_actions":3,
"segment_count":count,"checkpoint_offsets":offsets},
"original_header":{"repo_path":identity["source_path"],"source_commit":identity["source_commit"],"git_blob":identity["source_blob"],
"bytes":len(header),"sha256":sha(header),"owned_copy":str((VERIFY/"inputs/CellSixHoles17041.lean").relative_to(PACKET))},
"original_manifest":{"source_commit":identity["source_commit"],"git_blob":"495b38b277d8e9a0689fa1be8b8db3977455877b","sha256":sha((VERIFY/"inputs/manifest.json").read_bytes())},
"trace":{"proof_status":"untrusted_diagnostic_only","compact_paths_sha256":sha((diag/"compact-paths.json").read_bytes()),
"raw_stdout_sha256":sha((diag/"trace-00000.stdout.jsonl").read_bytes()),"receipt_sha256":sha((diag/"trace-00000.receipt.json").read_bytes()),
"all_full_frontier_reconstruction_checks":True,"all_code_quotient_checks":True,"terminal_pending":0,"terminal_code":0},
"toolchain":{"lean_version":"4.33.1","lean_commit":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"},
"local_diagnostic_policy":{"threads":1,"command_seconds":300,"heap_mib":2200,"rss_acceptance_limit_mib":2200,
"rss_measurement":"per-child wait4 rusage","native_diagnostic_is_proof":False},
"allowed_axioms":["propext","Classical.choice","Quot.sound"],
"foundation":foundations,"checkpoints":checkpoint_info,"original_segments":segments,"selected_batches":batches,
"final":final_info,"literal_audit":literal_info,"named_audit":named_info,
"selected_module_order":[x["module"] for x in selected],
"selected_source_bytes":sum(x["bytes"] for x in selected),
"axiom_target_count":len(axioms),
"final_symbolic_template_nonimport_sha256":"efee46424bf424a633ec9205359042ef83a4bfc628d8b774e40f9ca729f5a847",
"original_row_692_proved":False,"whole_H3_proved":False
}
for entry in selected:
    text=Path(entry["local_path"]).read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b",re.sub(r"/-.*?-/", "",text,flags=re.S)) if entry["module"]!="PureNumericDefault" else True
assert manifest["selected_source_bytes"]<512*1024
jwrite(VERIFY/"source-packet.json",manifest)
jwrite(BUILD/"source-packet.json",manifest)
print(json.dumps({"packet_root":str(PACKET),"manifest":str(VERIFY/"source-packet.json"),"segments":count,"batches":[b["segments"] for b in batches],
"terminal_actions":732,"selected_source_bytes":manifest["selected_source_bytes"],"selected_modules":len(selected),"axiom_targets":len(axioms)},sort_keys=True))

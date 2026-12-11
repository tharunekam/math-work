#!/usr/bin/env python3
"""Read-only source adaptation and six-module receipt review; never invokes Lean."""
import datetime,hashlib,io,json,pathlib,re,subprocess,zipfile
ROOT=pathlib.Path("/workspace/scratch/be1be249ffd4/mw-e107")
SEM=ROOT/"verification/e107-reduced-9538/session-3823/semantic"
OUT=ROOT/"verification/e107-reduced-9538/session-3823/independent"
INPUT=SEM/"inputs";GEN=INPUT/"conditional/generated"
MOD=ROOT/"lemmas/E107SemanticAssembly3823"
BASE=ROOT.parent/"runtime/e107-3823/base"
SDK=ROOT.parent/"runtime/elan/toolchains/leanprover--lean4---v4.33.1"
PIN="2c5ca191a5326ece13f334c262bce79f8d816863"
SNAPSHOT="d90aedaa8d16dfbcceef3d621af380eefb10d0f6"
# The owner's commit reapplied its sparse checkout. Read omitted stable files
# directly from the exact checkpoint; do not materialize or modify them.
_read_bytes=pathlib.Path.read_bytes
_read_text=pathlib.Path.read_text
def checkpoint_read_bytes(path):
    try:
        return _read_bytes(path)
    except FileNotFoundError:
        if not path.is_relative_to(ROOT):
            raise
        return subprocess.check_output(["git","show",SNAPSHOT+":"+str(path.relative_to(ROOT))],cwd=ROOT)
def checkpoint_read_text(path,encoding=None,errors=None):
    return checkpoint_read_bytes(path).decode(encoding or "utf-8",errors or "strict")
pathlib.Path.read_bytes=checkpoint_read_bytes
pathlib.Path.read_text=checkpoint_read_text
def sha(b):return hashlib.sha256(b).hexdigest()
def meta(p):
    b=p.read_bytes()
    return {"path":str(p.relative_to(ROOT)) if p.is_relative_to(ROOT) else str(p),"bytes":len(b),"sha256":sha(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def section(text,start,end):
    assert text.count(start)==1,start
    a=text.index(start);b=text.index(end,a);return text[a:b]
def normalize(s):return s.replace("private ","").strip()
idxp=SEM/"semantic-complete.json";index=json.loads(idxp.read_bytes());imeta=meta(idxp)
assert imeta["sha256"]=="39b6340b6a08b45c1bc7d3efde83b74dbb85912d85773a952bc6d1226ee37396"
for f,k in [("inputs/manifest.json","input_manifest_sha256"),("semantic-adaptation.json","adaptation_manifest_sha256"),("adapt-semantic.py","adaptation_script_sha256"),("geometry-adaptation.json","geometry_adaptation_sha256"),("verify-module.py","verification_driver_sha256"),("README.md","readme_sha256")]:
    assert meta(SEM/f)["sha256"]==index[k],f
assert not index["canonical_full_parent_object_imported"] and not index["official_stock_checker_run"]
assert not index["all_990_refutations_established_by_this_packet"] and not index["boolean_dispatch_used_as_semantic_premise"]
assert index["explicit_remaining_premise"]=="∀ i : Fin 990, E107Copy91.Refuted i.val"
assert meta(ROOT/index["shared_base_receipt"])["sha256"]==index["shared_base_receipt_sha256"]=="ed0f72ccbb337c475fd1510957e835b4e392da5ccc1f2b7de9b701d65c94762b"
inputs=json.loads((INPUT/"manifest.json").read_bytes());assert inputs["source_commit"]==PIN
bindings=[]
for item in inputs["files"]:
    p=INPUT/item["copy"];m=meta(p)
    assert all(m[k]==item[k] for k in ["bytes","sha256","git_blob"])
    assert p.read_bytes()==subprocess.check_output(["git","show",PIN+":"+item["path"]],cwd=ROOT)
    bindings.append({**m,"original_repository_path":item["path"],"source_commit":PIN})
# Authenticate extracted archived sources and receipt against the pinned ZIP itself.
archive=zipfile.ZipFile(io.BytesIO((INPUT/"verified-conditional.zip").read_bytes()))
archive_bindings=[]
for rel in ["receipt.json","inputs/E107IntegratedReadIndex.lean","inputs/RegisteredParent.lean","inputs/Relation.lean","inputs/V6.lean","project-core.py","replay-core.py"]:
    candidates=[n for n in archive.namelist() if n==rel or n.endswith("/"+rel)]
    assert len(candidates)==1,(rel,candidates)
    p=INPUT/"conditional"/rel
    assert archive.read(candidates[0])==p.read_bytes(),rel
    archive_bindings.append({"archive_member":candidates[0],**meta(p)})
historical=json.loads((INPUT/"conditional/receipt.json").read_bytes())
for name in ["E107IntegratedReadIndex","CoreAtomValue","CoreRows","CoreTraceAndFleet","CoreRegisteredH2","CoreSharedBridge"]:
    assert meta(GEN/(name+".lean"))["sha256"]==historical["modules"][name]["source_sha256"]
integrated=(GEN/"E107IntegratedReadIndex.lean").read_text()
atom=(GEN/"CoreAtomValue.lean").read_text()
rows=(GEN/"CoreRows.lean").read_text()
trace=(GEN/"CoreTraceAndFleet.lean").read_text()
chunk=(INPUT/"ChunkCore.lean").read_text()
classify=(INPUT/"ExactClassify.lean").read_text()
hosted=(INPUT/"HostedProof.lean").read_text()
copy=(INPUT/"CopyCore.lean").read_text()
comparisons=[
 ("Point",section(integrated,"abbrev Point :=","end OMA.E107ReachBridge"),section(chunk,"abbrev Point :=","end OMA.E107ReachBridge")),
 ("Atom",section(integrated,"inductive Atom where","private def entries"),section(chunk,"inductive Atom where","def pairs")),
 ("pairs/triples/lexTriple/shortChainId/endpointId/Atom.index",section(integrated,"private def pairs","def Atom.OK"),section(chunk,"def pairs","inductive Row")),
 ("Row/Lit/chainAtom/Row.lits",section(rows,"private inductive Row","private def Row.ready"),section(chunk,"inductive Row","def points")),
 ("points/afterP/gap/quadRows/chainRows/fiveRows/rows",section(rows,"private def points","private def Row.bounds"),section(chunk,"def points","def literalMask")),
 ("literalMask/encode",section(rows,"private def literalMask","private theorem literal_hold"),section(chunk,"def literalMask","def base")),
 ("base/raw",section(rows,"def base : Array Clause","theorem valid_of_rows"),section(chunk,"def base : Array Clause","-- Public count observations")),
 ("chooseFrom",section(trace,"private def chooseFrom","private theorem chooseFrom_mem"),section(chunk,"def chooseFrom","def select")),
 ("select",section(trace,"def select (mask","theorem all_selected {"),section(chunk,"def select (mask","end E107VerifiedSelection")),
 ("ordered validWords",section(classify,"private def validWords","private def choicesFor"),section(copy,"private def validWords","def unitsAt")),
 ("unitsAt",section(classify,"private def unitsAt","private def declared"),section(copy,"def unitsAt","def Refuted"))]
adapt=json.loads((SEM/"semantic-adaptation.json").read_bytes())
checked=[]
for name,a,b in comparisons:
    assert normalize(a)==normalize(b),name
    x={"declarations":name,"normalized_sha256":sha(normalize(a).encode()),"comparison":"exact after removing original private modifiers"}
    assert x in adapt["shared_definition_checks"];checked.append(x)
assert len(checked)==len(adapt["shared_definition_checks"])==11
# Directly verify every reused proof span in the generated files without executing the writer.
spans={
 "SemanticAtoms":[section(integrated,"private def entries","private def pairs"),section(integrated,"def Atom.OK","end OMA.E107ReachCNF"),section(atom,"noncomputable def Atom.value","end OMA.E107ReachCNF")],
 "SemanticRows":[section(rows,"private def Row.ready","private def points"),section(rows,"private def Row.bounds","private def literalMask"),section(rows,"private theorem literal_hold","def base : Array Clause"),section(rows,"theorem valid_of_rows","end OMA.E107ReachCNF")],
 "SemanticUnits":[section(trace,"def code (i : Nat)","end OMA.E107TraceSolver"),section(trace,"private theorem chooseFrom_mem","/-- Retain exactly"),section(trace,"theorem all_selected {","end E107VerifiedSelection"),section(trace,"theorem all_selected_append","\nend E107VerifiedSelection\n")],
 "SemanticAssembly":[classify.removeprefix("import Init\n").removesuffix("end OMA.E107CompactProof\n"),section(hosted,"private def fromTable","private def Allowed"),section(hosted,"private theorem noThree","private def selectedMask")]}
reused=[]
for name,chunks in spans.items():
    text=(MOD/(name+".lean")).read_text()
    for i,s in enumerate(chunks):
        assert s in text,(name,i)
        reused.append({"module":name,"span":i,"bytes":len(s.encode()),"sha256":sha(s.encode())})
for x in adapt["outputs"]:
    m=meta(ROOT/x["path"]);assert all(m[k]==x[k] for k in ["bytes","sha256"])
assembly=(MOD/"SemanticAssembly.lean").read_text()
assert re.search(r"private theorem unitsAt_eq_copy \(i : Nat\) : unitsAt i = E107Copy91\.unitsAt i := by\s+rfl",assembly)
assert assembly.count("(allCases : ∀ i : Fin 990, E107Copy91.Refuted i.val)")==3
assert "exact E107VerifiedSelection.all_selected_append (table_units h L) selectedMask" in assembly
assert not re.search(r"\b(?:traceChecks|cases_checked|checkBatch|native_decide)\b",assembly)
prefix="_private.lemmas.E107SemanticAssembly3823."
expected={
 "SemanticRegisteredH2":["OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"],
 "SemanticRowsBridge":["OMA.E107ReachBridge.target_of_rows","OMA.E107ReachBridge.Laws.toRows"],
 "SemanticAtoms":[prefix+"SemanticAtoms.0.OMA.E107ReachCNF.readIndex","OMA.E107ReachCNF.lookup_value"],
 "SemanticRows":["OMA.E107ReachCNF.valid_of_rows","OMA.E107ReachCNF.target_of_invalid_base"],
 "SemanticUnits":["OMA.E107TraceSolver.valid_more","E107VerifiedSelection.all_selected_append"],
 "SemanticAssembly":["OMA.E107CompactProof.validWords_ordered_product","OMA.E107CompactProof.word_mem_of_allowed",prefix+"SemanticAssembly.0.OMA.E107CompactProof.classify",prefix+"SemanticAssembly.0.OMA.E107CompactProof.unitsAt_eq_copy","OMA.E107CompactProof.rows_false_of_all_refuted","E107SemanticAssembly3823.rows_false_of_all_refuted","E107SemanticAssembly3823.registered_H2_of_all_refuted"]}
reviews=[];count=0
for item in index["modules"]:
    name=item["module"].rsplit(".",1)[1];assert name in expected
    src=ROOT/item["source"];obj=src.with_suffix(".olean");rp=ROOT/item["successful_receipt"]
    sm,om,rm=meta(src),meta(obj),meta(rp)
    assert sm["sha256"]==item["source_sha256"] and sm["bytes"]==item["source_bytes"] and om["sha256"]==item["object_sha256"] and rm["sha256"]==item["receipt_sha256"]
    no_comments=re.sub(r"/\-.*?\-/","",src.read_text(),flags=re.S)
    assert not re.search(r"\b(?:axiom|sorry|admit|unsafe|native_decide|implemented_by|sorryAx)\b",no_comments),name
    d=json.loads(rp.read_bytes())
    assert d["status"]=="passed" and d["source_sha256"]==sm["sha256"] and d["object_sha256"]==om["sha256"] and d["steps"]==item["steps"]
    assert d["compiler_bin_first_on_path"]==str(SDK/"bin")
    assert d["lean_path"]==":".join(map(str,[ROOT,BASE,SDK/"lib/lean"]))
    assert [x["label"] for x in d["steps"]]==["compile","kernel"]
    assert d["steps"][0]["command"]==[str(SDK/"bin/lean"),"-DwarningAsError=true","-R",str(ROOT),"-o",str(obj),str(src)]
    assert d["steps"][1]["command"]==[str(SDK/"bin/leanchecker"),"--verbose",item["module"]]
    streams=[]
    for st in d["steps"]:
        assert st["exit_code"]==0 and st["cwd"]==str(ROOT)
        for stream in ["stdout","stderr"]:
            p=rp.parent/(st["label"]+"."+stream);m=meta(p);assert m["sha256"]==st[stream+"_sha256"]
            assert not re.search(r"(^|\n).*\b(?:error|warning):",p.read_text())
            streams.append(m)
    found={}
    text=(rp.parent/"compile.stdout").read_text()
    for theorem,phrase,body in re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",text):
        assert theorem not in found;found[theorem]=[x.strip() for x in body.split(",") if x.strip()]
    assert list(found)==expected[name],(name,found)
    assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in found.values())
    assert {x["declaration"]:x["axioms"] for x in d["axiom_reports"]}==found
    assert d["axiom_reports"]==item["exact_named_axiom_reports"]
    count+=len(found)
    reviews.append({"module":name,"source":sm,"object":om,"receipt":rm,"streams":streams,"named_axioms":found,"strict_compile_exit":0,"separate_kernel_exit":0})
assert len(reviews)==6 and count==16
failed=[]
for name in ["SemanticRegisteredH2-001","SemanticAssembly-001"]:
    rp=SEM/"logs"/name/"receipt.json";d=json.loads(rp.read_bytes())
    assert d["status"]=="failed" and any(s["exit_code"]!=0 for s in d["steps"])
    failed.append({"attempt":name,"receipt":meta(rp),"exit_codes":[s["exit_code"] for s in d["steps"]],"counted_as_acceptance":False})
assert meta(idxp)==imeta
report={
 "schema":"e107-semantic-final-independent-review-v1","session":"sess-20261211-2010-3823","reviewer":"audit_prs","reviewed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
 "source_review_status":"PASS","observed_receipt_review_status":"PASS","semantic_complete":imeta,"stable_checkpoint_read_fallback":SNAPSHOT,
 "counts":{"source_modules":6,"strict_compile_commands":6,"separate_kernel_commands":6,"exact_named_axiom_reports":16,"shared_definition_equalities":11},
 "input_manifest":meta(INPUT/"manifest.json"),"input_bindings":bindings,"authenticated_archive_members":archive_bindings,"adaptation_manifest":meta(SEM/"semantic-adaptation.json"),"adaptation_script":meta(SEM/"adapt-semantic.py"),"shared_definition_comparisons":checked,"unchanged_proof_spans":reused,"modules":reviews,"failed_attempts_retained":failed,
 "mathematical_review":[
  "The original atom type, index formulas, ordered rows, literal encoding, base array and mask-selection machinery are reused with exact declaration identity apart from disclosed private visibility. No substitute SAT basis is introduced.",
  "SemanticAtoms keeps the exact atom reader/index proof and maps each atom to the original orientation, upper/lower chain, endpoint flag or negative-five-chain property. lookup_value links the Boolean valuation to that meaning.",
  "SemanticRows proves every generated row semantically from RowLaws, including atom readiness and bounds, then encodes satisfaction into Fleet107.Valid for the unchanged full base.",
  "SemanticUnits proves that declared true/false unit literals hold and that selecting any subset of base rows while retaining unit extras preserves validity.",
  "The entire original classification is retained. It uses the original ordered990 validWords and14 unit positions; the30-by33 factorization is kernel-checked and the original numeric word maps to an in-range case index.",
  "The copied fromTable/noThree/noFour/allowed/table_units bodies derive the allowed fourteen-sign word and original units from any table satisfying RowLaws.",
  "The new unitsAt_eq_copy is proved by definitional equality. Given allCases, the assembly applies the matching E107Copy91.Refuted case to the constructed valuation after restricting the full base to the unchanged selectedBase.",
  "The final registered_H2_of_all_refuted applies the already reviewed geometric target_of_rows adapter. Its full990-case premise remains explicit, with no Boolean-dispatch surrogate or unproved semantic conversion."
 ],
 "exact_public_interface":"(∀ i : Fin 990, E107Copy91.Refuted i.val) → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2",
 "foundation_review":meta(OUT/"foundation-final-review-20261211.json"),
 "registered_projection_review":meta(OUT/"semantic-projection-review.json"),
 "canonical_identity_correction":meta(OUT/"canonical-identity-correction.json"),
 "scope_limits":[
  "Conditional Init-only semantic projection; canonical full parent object is not imported and no official tools/check.sh acceptance is claimed.",
  "This packet does not establish all990 Refuted cases. The residual bank and the182-case complement require their own completed and source-bound verification evidence.",
  "The geometric R1 in canonical PR243568 is the Fin16 four-sign-case reducer, not92ea's numerical four-range research reducer.",
  "No Lean or kernel command was rerun by this reviewer. Original source ownership and da78's distinct support146 authentication scope are preserved."
 ]
}
p=OUT/"semantic-final-review-20261211.json";p.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps(meta(p),indent=2));print(json.dumps(report["counts"]))


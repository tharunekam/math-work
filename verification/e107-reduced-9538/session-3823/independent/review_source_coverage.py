#!/usr/bin/env python3
"""Read-only source/coverage audit. Does not run Lean or modify reviewed sources."""
import collections,datetime,hashlib,json,pathlib,re,subprocess
ROOT=pathlib.Path("/workspace/scratch/be1be249ffd4/mw-e107")
OUT=ROOT/"verification/e107-reduced-9538/session-3823/independent"
HEAD="2c5ca191a5326ece13f334c262bce79f8d816863"
SESSION="sess-20261211-2010-3823"
cache={}
def read(p):
    if p not in cache:
        cache[p]=subprocess.check_output(["git","show",HEAD+":"+p],cwd=ROOT)
    return cache[p]
def bind(p):
    b=read(p)
    return {"path":p,"commit":HEAD,"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def clean(s):
    out=[]; i=0; depth=0; string=False
    while i<len(s):
        if depth:
            if s.startswith("/-",i): depth+=1;i+=2
            elif s.startswith("-/",i): depth-=1;i+=2
            else:
                if s[i]=="\n": out.append("\n")
                i+=1
        elif string:
            if s[i]=="\\":
                out.extend("  ");i+=2
            elif s[i]=='"':out.append(" ");string=False;i+=1
            else:out.append("\n" if s[i]=="\n" else " ");i+=1
        elif s.startswith("/-",i):depth=1;i+=2
        elif s.startswith("--",i):
            j=s.find("\n",i);i=len(s) if j<0 else j
        elif s[i]=='"':out.append(" ");string=True;i+=1
        else:out.append(s[i]);i+=1
    assert depth==0 and not string
    return "".join(out)
def nums(s):return list(map(int,re.findall(r"\d+",s)))
def export_list(s):
    m=re.search(r"theorem refuted\s*:\s*∀ i ∈ \(\[([0-9,\s]*)\]\s*:\s*List Nat\),\s*E107Copy91\.Refuted i\s*:=\s*by",s)
    assert m,"exported semantic list contract absent"
    return nums(m[1])
def banned(s):
    return sorted(set(re.findall(r"\b(?:axiom|sorry|admit|unsafe|native_decide|implemented_by|extern|run_tac|elab|macro|initialize|partial|opaque|variable|variables|sorryAx|skipKernelTC)\b",clean(s))))
mp="verification/e107-reduced-9538/session-a639/support/batches/batches.json"
manifest=json.loads(read(mp))
assert len(manifest["batches"])==38
res=[];allids=[];totalrefs=0;totsteps=0
for bn,m in enumerate(manifest["batches"]):
    name=f"E107SupportBatchA639{bn:02d}";p=f"lemmas/{name}.lean"
    assert m["name"]==name
    b=read(p);s=b.decode();c=clean(s);binding=bind(p)
    assert all(binding[k]==m[k] for k in ["bytes","sha256","git_blob"]),(p,"digest")
    assert re.findall(r"^import (.+)$",c,re.M)==["E107MaskCutA639"]
    assert re.findall(r"^namespace (.+)$",c,re.M)==[name]
    assert re.findall(r"^end (.+)$",c,re.M)==[name]
    assert re.findall(r"^set_option (.+)$",c,re.M)==["maxHeartbeats 0","maxRecDepth 65536"]
    assert not banned(s),(p,banned(s))
    exported=export_list(c)
    samples=[(int(a),int(b)) for a,b in re.findall(r"^theorem sample(\d+)\s*:\s*E107Copy91\.Refuted (\d+)\s*:=\s*by",c,re.M)]
    assert exported==m["indices"]==[a for a,b in samples]
    assert all(a==b for a,b in samples) and len(exported)==len(set(exported))
    assert all(0<=i<990 for i in exported)
    tables=list(map(int,re.findall(r"^private def table(\d+)\s*:\s*Chunks\s*:=\s*fun j =>",c,re.M)))
    assert tables==exported
    declarations=re.findall(r"^(?:private )?(?:def|theorem)\s+(\w+)",c,re.M)
    expected={"refuted"}
    references=0;steps=0
    for i in exported:
        expected.update([f"table{i}",f"last{i}",f"sample{i}"])
        blocks=re.findall(rf"private def block{i}_(\d+)\s*:\s*List Nat\s*:=\s*\[([0-9a-fx,\s]*)\]",c)
        assert blocks and [int(x) for x,y in blocks]==list(range(len(blocks)))
        k=9552;bod=[f"have h0 := start {i} table{i}"]
        for bj,raw in blocks:
            j=int(bj);zs=[int(n,0) for n in re.findall(r"0x[0-9a-f]+|\d+",raw)]
            assert 1<=len(zs)<=32,(p,i,j,len(zs))
            expected.update([f"block{i}_{j}",f"ok{i}_{j}"])
            assert re.search(rf"private theorem ok{i}_{j}\s*:\s*checks {i} table{i} {k} block{i}_{j} = true := by decide \+kernel",c)
            references+=sum(1+((z>>14)&511) for z in zs);steps+=len(zs)
            k+=len(zs)
            bod.append(f"have h{j+1} : Certified {i} table{i} {k} := extend h{j} ok{i}_{j}")
        assert re.search(rf"private theorem last{i}\s*:\s*atId {i} table{i} {k-1} = Fleet107.empty := by decide \+kernel",c)
        bod.append(f"exact finalize (k := {k-1}) h{len(blocks)} last{i}")
        found=re.search(rf"theorem sample{i}\s*:\s*E107Copy91\.Refuted {i}\s*:=\s*by(.*?)(?=\n(?:private def|theorem refuted))",c,re.S)
        assert found and " ".join(found[1].split())==" ".join(" ".join(bod).split()),(p,i,"semantic proof body")
    assert set(declarations)==expected and len(declarations)==len(expected),(p,"extra/missing declarations")
    assert references==m["references"],(p,references,m["references"])
    tail=c[c.index("theorem refuted"):]
    assert [int(x) for x in re.findall(r"· exact sample(\d+)",tail)]==exported
    res.append({**binding,"namespace":name,"indices":exported,"count":len(exported),"references":references,"resolution_steps":steps,"contract":"forall i in literal index list, E107Copy91.Refuted i","manifest_match":True,"sample_proofs_structurally_checked":True,"admissions_or_custom_axioms_found":[]})
    allids+=exported;totalrefs+=references;totsteps+=steps
    if bn%10==0: print(f"Reviewed residual module {bn:02d}",flush=True)
assert len(allids)==808 and len(set(allids))==808
copy="verification/e107-reduced-9538/session-b95b/numeric/copy-batch/CopyBatch.lean"
cs=read(copy).decode()
cm=re.search(r"theorem allChecked \(i : Nat\) \(hi : i ∈ \[([0-9,\s]+)\]\) : Refuted i := by",cs)
assert cm
copyids=nums(cm[1])
assert len(copyids)==33 and len(set(copyids))==33
assert list(map(int,re.findall(r"^import Copy(\d+)$",cs,re.M)))==copyids
assert list(map(int,re.findall(r"· exact fallback(\d+)",cs)))==copyids
support="lemmas/E107SupportShortA639.lean";ss=read(support).decode();supportids=export_list(ss)
mask="lemmas/E107MaskSampleA639.lean";ms=read(mask).decode();maskids=export_list(ms)
bound="lemmas/E107Bounded373A639.lean";bs=read(bound).decode()
assert re.search(r"theorem refuted\s*:\s*E107Copy91\.Refuted 373\s*:=\s*by",bs)
assert len(supportids)==146 and len(set(supportids))==146
assert maskids==[13,21,22,25,26]
families={"copy_batch_33":copyids,"bounded_373":[373],"mask_5":maskids,"support_146":supportids}
prior=set().union(*(set(v) for v in families.values()))
assert len(prior)==182 and sorted(prior)==manifest["prior"]
assert not(prior&set(allids)) and prior|set(allids)==set(range(990))
pairs=[]
keys=list(families)
for a,n in enumerate(keys):
    for m in keys[a+1:]:
        pairs.append({"left":n,"right":m,"intersection":sorted(set(families[n])&set(families[m]))})
assert [x for x in pairs if x["intersection"]]==[{"left":"copy_batch_33","right":"support_146","intersection":[60,63,905]}]
disjoint={"copy_batch_33":copyids,"bounded_373":[373],"mask_5":maskids,"support_only_143":sorted(set(supportids)-set(copyids)),"residual_808":allids}
assert sum(map(len,disjoint.values()))==990 and len(set().union(*(set(v) for v in disjoint.values())))==990
for p in [copy,support,mask,bound,"lemmas/E107MaskCutA639.lean","lemmas/E107SupportCoreA639.lean","verification/e107-reduced-9538/session-b95b/numeric/copy-batch/CopyCore.lean"]:
    assert not banned(read(p).decode()),(p,banned(read(p).decode()))
cp="verification/e107-reduced-9538/session-b95b/numeric/copy-batch/CopyCore.lean"
core=read(cp).decode()
assert "def Refuted (i : Nat) : Prop := ∀ (v : Nat → Bool)," in core
assert "¬ Fleet107.Valid v (OMA.E107TraceSolver.caseDB selectedBase (unitsAt i))" in core
assert "valid_of_reader_case h packedRows_eq" in core
maskcore=read("lemmas/E107MaskCutA639.lean").decode()
assert "caseDB (ofReader 9538 packedClause) (E107Copy91.unitsAt i)" in maskcore
assert "valid_of_reader_case hd packedRows_eq" in maskcore
report={
 "schema":"e107-independent-source-coverage-v1","session":SESSION,"reviewer":"audit_prs","reviewed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
 "source_head":HEAD,"scope":"Independent read-only source and exact finite coverage review; no Lean/compiler/kernel reruns or remote mutations.",
 "status":"PASS_SOURCE_AND_COVERAGE; residual compile and kernel acceptance remains separately pending",
 "manifest":bind(mp),"residual":{"module_count":38,"distinct_indices":808,"references":totalrefs,"resolution_steps":totsteps,"total_source_bytes":sum(x["bytes"] for x in res),"modules":res},
 "prior_families":{k:{"indices":v,"count":len(v)} for k,v in families.items()},
 "prior_source_bindings":[bind(p) for p in [copy,bound,mask,support]],
 "pairwise_intersections":pairs,"prior_distinct_count":182,"manifest_prior_matches_actual_exports":True,
 "disjoint_cover":{k:{"indices":v,"count":len(v)} for k,v in disjoint.items()},
 "coverage_assertions":{"universe":"all integers 0 <= i < 990","duplicate_residual_indices":[],"missing":[],"out_of_range":[],"residual_prior_overlap":[],"pairwise_disjoint_after_explicit_assignment":True,"cardinality":990},
 "semantic_contract":{
  "Refuted":"forall v : Nat -> Bool, not Fleet107.Valid v (OMA.E107TraceSolver.caseDB selectedBase (E107Copy91.unitsAt i))",
  "not_boolean_dispatch":"Each sample theorem derives semantic contradiction from certified resolution and the empty clause. The Boolean checks are kernel-decidable premises discharged in the source; these are not claims that the old trace dispatcher returns true.",
  "selected_basis":"Residual files import only E107MaskCutA639, which uses caseDB (ofReader 9538 packedClause) (E107Copy91.unitsAt i), then valid_of_reader_case with packedRows_eq to the unchanged selectedBase.",
  "checked_skeleton":"Every residual module's literals, sample index, table index, contiguous block offsets from 9552, kernel-decided checks, last empty clause, semantic start/extend/finalize chain and exported list were cross-checked.",
  "base_bindings":[bind(p) for p in [cp,"lemmas/E107MaskCutA639.lean","lemmas/E107SupportCoreA639.lean"]]
 },
 "axiom_scope":"No custom axiom declarations, sorry/admit, unsafe code, native_decide or evaluation overrides were found in the reviewed source. Exact transitive axiom/compile/kernel receipts must be supplied separately by the runtime verifier.",
 "attribution":{"residual_author":"sess-20261210-0037-a639","copy_batch":"sess-20261210-0027-b95b","preserve":["W9061580","W9061629","2b25","bdd2","b23a","b95b","92ea","a639"],"review_does_not_transfer_source_ownership":True},
 "ownership_boundary":{"support146_original_receipt_authentication":"sess-20261211-2011-da78, concurrent scope introduced by 49fa110; not duplicated here","session3823":"semantic adapter plus verification of existing 808-case residual bank","publication":"No registered H2 acceptance or publication claimed."},
 "pending":["Review new semantic assembly source and exact compiler/kernel receipts when stable.","Integrate residual and prior-family runtime receipts only after successful exact source/object/axiom binding.","Reuse support146 receipt authentication from da78 without duplicate archival work."]
}
OUT.mkdir(parents=True,exist_ok=True)
dst=OUT/"source-coverage-review.json";dst.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
b=dst.read_bytes()
print(json.dumps({"report":str(dst),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"residual":len(allids),"prior":len(prior),"references":totalrefs,"steps":totsteps,"overlaps":[x for x in pairs if x["intersection"]]},indent=2))


"""Assemble the selected whole roots using checked forest composition."""
import argparse
import json
from pathlib import Path
import re
import shutil
from datetime import datetime, timezone

import assemble_linear_solution as asm
from generate_forest_chunks import emit, HEADER
from generate_linear_plan import LinearTree
from prepare_no281_forest import PROOF_HEADER


ROOTS = {"no281": ("a", "no383Initial", "no383_initial_absent"),
         "with281": ("b", "with281Initial", "with281_initial_absent")}
PACKED = """
/-- Zero occupies one bit. All other opcodes occupy a tag bit and five data bits.
    The explicit count preserves trailing zero opcodes. -/
private def decodeOpcodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, data =>
    if data % 2 = 0 then 0 :: decodeOpcodes n (data / 2)
    else (data / 2 % 32) :: decodeOpcodes n (data / 64)

/-- Compact notation for a proposed child state. Each split checks the whole
    ordered list of children against the actual state transition. -/
private def child (s : State) (r a : ℕ) : State :=
  ⟨r :: removeCost ((r+1) / 2^a) s.tokens, s.exponent+a, r+1⟩
"""


def encode(ops):
    if not all(0 <= op < 32 for op in ops):
        raise ValueError("An opcode does not fit in five bits")
    data = 0
    for op in reversed(ops):
        data = data*2 if op == 0 else data*64+2*op+1
    read = data
    for op in ops:
        decoded, read = (0,read//2) if read%2 == 0 else ((read//2)%32, read//64)
        if decoded != op:
            raise ValueError("Opcode encoding did not round trip")
    assert read == 0
    return data


def state_key(state):
    ps,v,n = state
    return tuple(ps),v,n


def grouped(trees, limit, packed, research, cached, shared=False, starts=None):
    starts=starts or {}
    raw, stats = emit(trees,limit,starts)
    assert raw.decode().startswith(HEADER)
    body = raw.decode()[len(HEADER):]
    header = PROOF_HEADER.replace("childrenFused isComposite","childrenFusedBounded isComposite")
    header = header.replace("childrenFused_eq isComposite", "childrenFusedBounded_eq isComposite")
    if cached:
        header=header.replace("private def L := leafOKLinearDirect isComposite","private def L := ShortPureTable.leafOKLinearTable")
        header=header.replace("(leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) sm)",
                              "(ShortPureTable.leafOKLinearTable_sound sm)")
    if shared:
        if not cached:
            raise ValueError("The combined cache needs the short-oracle pure table")
        header=header.replace("private def L := ShortPureTable.leafOKLinearTable",
                              "private def L := SharedPrice.hotPureLeaf")
        header=header.replace("(ShortPureTable.leafOKLinearTable_sound sm)",
                              "(SharedPrice.hotPureLeaf_sound sm)")
    if not research:
        header="\n".join(line for line in header.splitlines() if not line.startswith("#print"))+"\n"
    if packed:header+=PACKED
    tags = {ROOTS[t.label][0]:t for t in trees}
    indices = {k:{state_key(s):i for i,s in t.states.items()} for k,t in tags.items()}
    parents = {k:{j:i for i,kids in t.kids.items() for j in kids} for k,t in tags.items()}
    aliases = {k:{} for k in tags}
    rendered=[]; roots=[]; counts={"groups":0,"splits":0,"opcodes":0}; largest=0
    for line in body.splitlines():
        decl = re.fullmatch(r"private def ([ab])(\d+) : State := (.+)",line)
        if decl:
            tag,number,literal=decl.groups(); alias=tag+number;tree=tags[tag]
            if literal in ("no383Initial","with281Initial"):
                assert literal == ROOTS[tree.label][1]
                aliases[tag][0]=alias
            else:
                match=re.fullmatch(r"⟨\[([\d,]*)\],(\d+),(\d+)⟩",literal)
                assert match is not None,literal
                ps=tuple(map(int,filter(None,match[1].split(","))))
                actual=(ps,int(match[2]),int(match[3])); i=indices[tag][actual]
                if i==starts.get(tree.label,0):
                    assert alias == tag+"1" and i!=0
                    aliases[tag][i]=alias
                    rendered.append(line)
                    continue
                j=parents[tag][i]; parent=state_key(tree.states[j]); delta=actual[1]-parent[1]
                r=ps[0];cost=(r+1)//(2**delta);remaining=[]
                for q in parent[0]:
                    if 1<q and cost%q==0:cost//=q
                    else:remaining.append(q)
                assert cost==1 and ((r,*remaining),parent[1]+delta,r+1)==actual
                assert j in aliases[tag],(alias,j)
                if packed:line=f"private def {alias} := child {aliases[tag][j]} {r} {delta}"
                aliases[tag][i]=alias
        group=re.match(r"private theorem (g[ab]\d+) : Every",line)
        if group:
            m=re.search(r":= block \[([\d,]*)\] _ \(by decide \+kernel\)",line)
            assert m is not None
            ops=list(map(int,m[1].split(",")))
            if packed:
                line=line[:m.start()]+f":= block (decodeOpcodes {len(ops)} {encode(ops)}) _ (by decide +kernel)"
            largest=max(largest,len(ops));counts["groups"]+=1;counts["opcodes"]+=len(ops)
        split=re.match(r"private theorem (h[ab]\d+) : Safe",line)
        if split:counts["splits"]+=1
        rendered.append(line)
        if research and group and (counts["groups"]-1)%8==0:rendered.append("#print axioms "+group[1])
        if research and split and (counts["splits"]-1)%8==0:rendered.append("#print axioms "+split[1])
        if line.startswith("theorem ") and "_absent" in line:
            name=line.split()[1];roots.append(name)
            if research:rendered.append("#print axioms "+name)
    assert roots == [ROOTS[t.label][2] if not starts.get(t.label,0) else
        f'{t.label}_child{t.states[starts[t.label]][0][0]}_absent' for t in trees]
    assert counts["opcodes"]+counts["splits"] == sum(t.tails[starts.get(t.label,0)]-starts.get(t.label,0) for t in trees)
    assert largest<=limit
    return header+"\n".join(rendered)+"\n", dict(grouping=stats["roots"],**counts,
        maximum_forest=largest,original_forest_sha256=stats["sha256"],
        input_programs={t.label:{"sha256":t.digest,"full_nodes":len(t.code),
            "slice":[starts.get(t.label,0),t.tails[starts.get(t.label,0)]],
            "slice_sha256":asm.common.sha(t.code[starts.get(t.label,0):t.tails[starts.get(t.label,0)]]),
            "nodes":t.tails[starts.get(t.label,0)]-starts.get(t.label,0)} for t in trees},
        packed=packed,all_encoded_opcodes_roundtripped=packed,all_state_reconstructions_checked=True)


def assemble(trees, limit, packed, research, cached, shared=False, starts=None):
    pieces=["import Mathlib\n\nopen scoped BigOperators\n\n" if research else asm.exact_header()]
    records=[]
    names=asm.KERNEL_COMPONENTS+asm.DIRECT+asm.FUSED_DISPATCH+[asm.C+"CertificateBoundedChoices.lean"]
    if cached:names+=[asm.C+"ShortPureTable.lean"]
    if shared:names+=[asm.C+"CertificateSharedPrice.lean",asm.C+"SharedPriceBands100.lean"]
    if not research:names+=asm.ROOT_INITIAL
    for name in names:
        text, record=asm.source_component(name,probe=False,fast=True)
        if cached and name==asm.C+"ShortPureTable.lean":
            record["specialization"]="All nine prices were independently recomputed using the short proper-factor dispatcher. Each entry is an ordinary closed kernel obligation."
            if research:
                text += "\n#print axioms FleetCertificate.ShortPureTable.roundedPure_eq_concretePureTable\n"
                text += "#print axioms FleetCertificate.ShortPureTable.leafOKLinearTable_sound\n"
        if shared and name==asm.C+"SharedPriceBands100.lean":
            supplement, extra_record=asm.source_component(asm.C+"SharedPurePrice.lean",probe=False,fast=True)
            close="end FleetCertificate.SharedPrice"
            assert text.rstrip().endswith(close)
            text=text.rstrip()[:-len(close)]+supplement[supplement.index("def hotPureLeaf"):]
            record["combined_component"]=extra_record
            record["assembled_together_sha256"]=asm.common.sha(text.encode())
            if research:
                text+="\n#print axioms FleetCertificate.SharedPrice.hotTable_valid\n"
                text+="#print axioms FleetCertificate.SharedPrice.hotPureLeaf_eq\n"
                text+="#print axioms FleetCertificate.SharedPrice.hotPureLeaf_sound\n"
        records.append(record);pieces.append(asm.section(text))
    plan, data=grouped(trees,limit,packed,research,cached,shared,starts)
    pieces.append(asm.section(plan))
    if not research:
        n="FleetCertificate.ForestChunks."
        pieces.append(asm.common.exact_solution(n+ROOTS["no281"][2],n+ROOTS["with281"][2]))
    source="".join(pieces)
    m=dict(status="UNVERIFIED_RESEARCH_ROOT" if research else "UNVERIFIED_EXACT_ASSEMBLY",
        generated_at_utc=datetime.now(timezone.utc).isoformat(),root_labels=[t.label for t in trees],
        components=records,plan=data,source_bytes=len(source.encode()),source_sha256=asm.common.sha(source.encode()),
        choice_filter="childrenFusedBounded",bounded_equality_receipt="47301493922",
        oracle="W20ShortFactorDispatch.isComposite",cached_pure=cached,shared_price_bands=100 if shared else 0,
        target=asm.common.TARGET_ID,checker_commit=asm.common.CHECKER_COMMIT,
        formal_commit=asm.common.FORMAL_COMMIT,kernel_accepted=False,exact_target_acceptance=False)
    if not research:
        m.update(static_screen=asm.common.static_checks(source),
            remaining_size_bytes=asm.common.LIMIT-len(source.encode()),target_type=asm.common.TARGET_TYPE,
            first_import=asm.common.IMPORT_MODULE,upstream_path="proofs/"+asm.common.TARGET_ID+".lean")
    return source,m


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root",choices=["both",*ROOTS],default="both")
    ap.add_argument("--limit",type=int)
    ap.add_argument("--packed",action="store_true")
    ap.add_argument("--cached-pure",action="store_true")
    ap.add_argument("--shared-prices",action="store_true")
    ap.add_argument("--child751",action="store_true")
    ap.add_argument("--output",type=Path)
    args=ap.parse_args();research=args.root!="both"
    if args.limit is None:
        args.limit=256 if args.packed or args.root=="no281" else (384 if research else 512)
    if args.limit < 1:
        raise ValueError("The group limit must be a positive integer")
    if args.child751 and args.root!="no281":raise ValueError("Choose the no281 root for child 751")
    labels=list(ROOTS) if not research else [args.root]
    trees=[LinearTree(label) for label in labels]
    starts={"no281":1} if args.child751 else None
    if starts:
        tree=trees[0]
        assert tree.kids[0][0]==1 and tree.tails[1]==594
        assert state_key(tree.states[1])==((751,3,3,3,3,31,127),31,752)
    source,m=assemble(trees,args.limit,args.packed,research,args.cached_pure,args.shared_prices,starts)
    if m["source_bytes"] > asm.common.LIMIT:
        raise ValueError(f"Source requires {m['source_bytes']} bytes. Increase the group limit or use --packed.")
    kind="packed" if args.packed else "literal"
    variant=f"{args.root}-grouped-bounded-{kind}-{args.limit}"+("-cached" if args.cached_pure else "")
    if args.shared_prices: variant+="-shared100"
    if args.child751: variant+="-child751"
    base=asm.ROOT.parent/"verifier-w20" if research else asm.ROOT/"assembled"
    dest=args.output or base/variant;dest.mkdir(parents=True,exist_ok=True)
    (dest/("probe.lean" if research else "proof.lean")).write_text(source)
    (dest/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    if research:
        template=asm.ROOT.parent/"verifier-w20"/"linear-integration"
        req=json.loads((template/"probe_request.json").read_text())
        req.update(source_sha256=m["source_sha256"],timeout_seconds=1800,helper_sources=[
            {"file":r["file"],"bytes":r["raw_bytes"],"sha256":r["raw_sha256"]} for r in m["components"]],
            purpose=f"Research kernel check of {args.root}, slice {m['plan']['input_programs'][args.root]['slice']}, group limit {args.limit}.")
        (dest/"probe_request.json").write_text(json.dumps(req,indent=2)+"\n")
        for f in ("driver.py","probe_driver.py","elan-init.sh"):shutil.copyfile(template/f,dest/f)
    print(json.dumps(dict(directory=str(dest),bytes=m["source_bytes"],sha256=m["source_sha256"],
        groups=m["plan"]["groups"],splits=m["plan"]["splits"],roots=labels)))

if __name__=="__main__":main()

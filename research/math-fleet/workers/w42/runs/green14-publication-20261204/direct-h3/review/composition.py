"""Verify the submitted H3 reduction interfaces, endpoint types, exhaustive cases and raw receipts."""
from pathlib import Path
from itertools import product
import hashlib
import json
import re

folder = Path(__file__).resolve().parent
sources = folder.parent / "green14_h3_direct"
manifest = json.loads((sources / "inputs/manifest.json").read_text())
receipts = json.loads((folder / "raw-archived-verdicts.json").read_text())
candidate = next((sources / "proofs").glob("*.lean"))
body = candidate.read_text()
arg = lambda s: " ".join(s.split())
digest = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
ns = lambda s: "OMA.R_" + s.replace(".", "_")
target = candidate.stem
base = target.rsplit(".",1)[0]
inputs = {Path(row['path']).stem:(sources/'inputs'/f"{row['seq']}.lean").read_text() for row in manifest}
assert digest(candidate.read_bytes()) == "d022a0aa41dbbddf5c57dd809cdf623aaac877d50ec1e8d6ae614e1591609f30"
assert blob(candidate.read_bytes()) == "263f4306eb3e0cfb2b9bc10c301b33908bcc1a75"
assert re.findall(r"^import (.*)$",body,re.M)==["OMAReductions.R_"+base.replace(".","_"),"Mathlib"]
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by|run_tac)\b",body)
assert not re.search(r"^namespace OMA\.R_",body,re.M)
assert set(re.findall(r"^set_option (.*)$",body,re.M)) == {"maxHeartbeats 0 in","maxRecDepth 30000 in"}
assert body.count((sources/"certificate.lean").read_text().strip())==1
parent = sources/"reductions"/(base+".lean")
assert blob(parent.read_bytes())=="e54a83220f9c5802e87c2fc0f06f801618cce7df"
def props(source):
    return {k:arg(v) for k,v in re.findall(r"^def (H\d+) : Prop :=\n(.*?)\n\n",source,flags=re.M|re.S)}
def extract_colors(statement):
    color_re = r"r \(Fin.ofNat 217 (\d+)\) = (true|false) →"
    colors = dict(re.findall(color_re,statement))
    return re.sub(color_re,"",statement).split(),colors
reductions={key:s for key,s in inputs.items() if re.search(r"\.R\d+$",key)}
scopes=dict(re.findall(r"^namespace (OMA\.W315Gap112Cases\w+)\n(.*?)^end \1$",body,re.S|re.M))
names={}
registered=props(parent.read_text())["H3"]
for k,v in reductions.items():
    matches=[scope for scope,s in scopes.items() if props(s)==props(v)]
    assert len(matches)==1
    names[k]=matches[0]
arms={}
for k,src in reductions.items():
    transformed=src.split("import Mathlib\n")[1].strip()
    for original in sorted(names,key=len,reverse=True):
        transformed=transformed.replace(ns(original),names[original])
    assert transformed in body
    m=k.rsplit(".",1)[0]
    if m==target: higher=registered
    else:
        prop,hn=m.rsplit(".",1);higher=props(reductions[prop])[hn]
    hcore,hcolors=extract_colors(higher)
    children=[extract_colors(props(src)["H"+str(n)]) for n in range(1,5)]
    assert all(c==hcore and hcolors.items()<=colors.items() for c,colors in children)
    extras=sorted({q for _,colors in children for q in colors if q not in hcolors},key=int)
    assert len(extras)==3
    for assignment in product(["false","true"],repeat=len(extras)):
        marks=dict(hcolors,**dict(zip(extras,assignment)))
        assert sum(colors.items()<=marks.items() for _,colors in children)==1
    arms[k]={"colors_tested":extras,"assignments_tested":8}
applications={x:(t,fn,args.split()) for x,t,fn,args in re.findall(
    r"^theorem ([\w.]+) : ([\w.]+) :=\n  ([\w.]+)\n((?:    [\w.]+(?:\n|$)){4})",body,re.M)}
assert len(applications)==4
reached=set();certificates={}
def verify(k,name):
    assert k not in reached; reached.add(k)
    source=inputs[k]
    if k not in reductions:
        heap=re.search(r"^namespace OMA\.W315Gap112Heap(\d+)",source,re.M)[1]
        assert name=="OMA.W315Gap112Case3Certificate.Heap"+heap+".endpointCase"
        exported=arg(re.search(r"\ndef endpointCase :\s*(.*?) := by",source,re.S)[1])
        owner,hn=k.rsplit(".",1); assert exported==props(reductions[owner])[hn]
        scope=body.split("\nnamespace Heap"+heap+"\n")[1].split("\nend Heap"+heap+"\n")[0]
        assert exported==arg(re.search(r"\ndef endpointCase :\s*(.*?) := by",scope,re.S)[1])
        assert source.split("private def board",1)[1].split("private def splitHint",1)[0].strip() in body
        assert source.split("private def splitClosed",1)[1].split("private def prefix0",1)[0].strip() in body
        certificates[k]=int(heap); return
    t,fn,args=applications[name]; assert fn==names[k]+".main"
    owner,hn=k.rsplit(".",1)[0].rsplit(".",1)
    assert t==(ns(owner) if owner==base else names[owner])+"."+hn
    for i,a in enumerate(args,1):
        step=k+".H"+str(i)
        verify(step if step in inputs else step+".R1",a)
verify(target+".R1","OMA.solution")
assert reached==inputs.keys()
for x in manifest:
    src=inputs[Path(x['path']).stem].encode()
    assert digest(src)==x['sha256'] and blob(src)==x['git_blob']
    raw=receipts[str(x['seq'])]
    assert digest(raw.encode())==x['receipt_sha256']
    v=json.loads(raw)
    assert v['verdict']=='accepted' and v['ok'] and v['file']==x['path']
    audit=v['log'].split("OMA_AUDIT_")[-1].splitlines()[-1]
    assert audit.startswith("'"+v['theorem']+"' depends on axioms: ")
    ax=set(re.search(r"\[(.*)\]",audit)[1].split(", "))
    assert ax<=set(["propext","Classical.choice","Quot.sound"])
numeric=json.loads((folder/"numeric-replay.json").read_text())
stats={k:sum(x.get(k,0) for x in numeric) for k in sorted({k for x in numeric for k in x
    if k.startswith(('bounded','explicit','original_state','packed'))})}
report={"status":"pass for independent mathematical, source and computational review",
    "target":target,"target_expression":ns(base)+".H3","registered_statement":registered,
    "canonical_parent_git_blob":blob(parent.read_bytes()),"source_bytes":candidate.stat().st_size,
    "source_sha256":digest(candidate.read_bytes()),"source_git_blob":blob(candidate.read_bytes()),
    "certificate_sha256":digest((sources/"certificate.lean").read_bytes()),
    "deterministic_rebuild":(folder/'rebuild'/candidate.name).read_bytes()==candidate.read_bytes(),
    "source_archive_commit":"35b54fea7f75b00d7e1eb7e8c2e27620883af0ab",
    "original_receipts_checked":sorted(x['seq'] for x in manifest),
    "original_source_and_raw_archived_verdicts_hashes_verified":True,
    "logic":[
        "Closed s rules out any coloring compatible with s and avoiding red 3-progressions and blue 15-progressions. Compatibility guarantees all true red positions remain in the candidate mask. Existing reflected/doubled/half-state invariants justify excluding completes of a red triple on choosing red.",
        "The new validates_sound is structural induction on the finite Certificate, generalized over the input state. A terminal can close only through the provided universal implication checkLeaf s i = true → Closed s. The actual application supplies the proved check_sound 218, not an arbitrary successful Bool.",
        "A branch requires both children, choose then erase at the same point. The disjunction HasRed c p or its negation exhausts all compatible colorings. A forced step requires the computed rawAction on that exact state and valid 15-AP row to equal forced a d p; the sole candidate must be red. Conflict requires an empty valid 15-AP row. Both derive through raw_sound and the existence of a red point in every such row. Failed checks and fuel exhaustion return false.",
        "Each finite-Fin217 coloring is extended by a red position 217. Blue 15-progressions ending there are impossible. A shorter red triple or blue run contradicts the input assumptions; the remaining red triple ends at 217 and its first two red points yield d in Fin109. The endpoint statements retain their original size bounds and hypotheses.",
        "The four archived reduction bodies match the candidate up to systematic local namespace renaming. Each direct leaf has the exact corresponding parent's Hn type, the four term applications bind all sixteen arguments to the correct subproblems, and the root exports only the canonical H3. Each four-way partition is disjoint and exhaustive over all eight assignments to its three newly inspected points.",
        "The independent Python replay rebuilt all arithmetic-progression masks and convolution taps from the 218-point board, checked the decoded bit index for every relevant row and point, reconstructed every archived state transition from the emitted packets, and replayed each bounded terminal search. The largest observed search depth was 29 of 218."
    ],"branch_partitions":arms,"endpoints":certificates,"replay":stats,
    "max_bounded_depth":max(x['max_bounded_depth'] for x in numeric),
    "replay_script_sha256":digest((folder/"replay.py").read_bytes()),"numeric_report_sha256":digest((folder/"numeric-replay.json").read_bytes()),
    "assurance_limit":"Independent Python calculation and mathematical/source review. The combined Lean artifact needs its own official execution and nonce-bound final axiom audit."}
assert report['deterministic_rebuild']
out=folder/"green14-h3-independent-review.json"
out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(out, digest(out.read_bytes()), stats)

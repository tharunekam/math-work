import urllib.request,zipfile,hashlib,json,re,base64,io
from pathlib import Path
raw=(Path(__file__).resolve().parent/"artifact.zip").read_bytes()
artifact_sha=hashlib.sha256(raw).hexdigest()
assert artifact_sha=="02c4e4edd4b6ec660716b1e72dc98edcf576bfec44b1b71749659c0bdab55369"
archive=zipfile.ZipFile(io.BytesIO(raw))
read=lambda name:archive.read(name)
receipt=json.loads(read("receipt.json")); trusted=json.loads(read("trusted-inputs.json"))
assert receipt["state"]=="accepted"
assert receipt["candidate"]=="a67c39dfbb1c1c106afd0db17b4436b79155c866"
assert receipt["upstream_base"]=="47ee99a050ab186e2c9359db9a48337e3f2725e5"
assert receipt["pins"]["formal"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert receipt["pins"]["mathlib"]=="0df444a360eaa60ab8c11dca51a86af692955474"
assert "version 4.33.1" in receipt["lean_version"]
checks=[x for x in receipt["commands"] if "tools/check.sh" in x["command"]]
assert len(checks)==2 and all(x["exit_code"]==0 for x in checks)
expected=[
("reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.lean","29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f","OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.main","OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H1"),
("proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1.lean","cdee8a947b5807285b0800bb85ff051c98c31737","OMA.solution","OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H1")]
bindings=[]
for i,(path,blob,thm,target) in enumerate(expected,1):
    source=read("sources/"+path)
    actual=hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
    assert actual==blob
    entry=receipt["files"][i-1]
    assert entry["path"]==path and entry["blob"]==actual and entry["checker_exit_code"]==0
    assert hashlib.sha256(source).hexdigest()==entry["sha256"]
    verdict=json.loads(read(f"verdict-{i}.json"))
    assert verdict==entry["verdict"]
    assert verdict["file"]==path and verdict["theorem"]==thm and verdict["target"]==target
    assert verdict["ok"] and not verdict["errors"] and verdict["verdict"]=="accepted"
    assert "OMA guard: ok" in verdict["log"]
    matched=re.search(re.escape("'"+thm+"'")+r" depends on axioms: \[([^\]]*)\]",verdict["log"])
    assert matched
    axioms={s.strip() for s in matched[1].split(",")}
    assert axioms <= {"propext","Classical.choice","Quot.sound"}
    assert read(f"stock-{i}.stdout")==b""
    bindings.append({"path":path,"git_blob":actual,"sha256":entry["sha256"],"bytes":len(source),"checker_exit_code":0,"verdict":"accepted","theorem":thm,"target":target,"axioms":sorted(axioms)})
keys=["tools/check.sh","tools/lint.py","tools/oma_guard.lean","tools/oma_audit.lean","tools/oma_stage.lean","tools/proof_checkout.py","data/catalog.json"]
summary={"session":"sess-20261210-0037-a639","status":"accepted","run":"https://github.com/tharunekam/math-work/actions/runs/48442714743","job_id":148798314813,"artifact_id":16354735823,"artifact_sha256":artifact_sha,"receipt_sha256":hashlib.sha256(read("receipt.json")).hexdigest(),"candidate":receipt["candidate"],"harness_commit":receipt["harness_commit"],"upstream_base":receipt["upstream_base"],"upstream_tree":receipt["upstream_tree"],"local_overlay_commit":receipt["check_commit"],"lean_version":receipt["lean_version"],"formal":receipt["pins"]["formal"],"mathlib":receipt["pins"]["mathlib"],"checker_inputs":{k:trusted[k] for k in keys},"files":bindings,"commands":checks,"notes":["Both source Git blobs and SHA256 digests independently recomputed from the downloaded artifact.","Both stock stdout files are empty.","Each raw verdict contains one nonfatal duplicate-module-docstring warning produced in the guard-inserted submission; no Lean errors were reported.","This accepts the reduction and endpoint transport H1 only. The mathematical H2 and original Erdos1191(i) remain open.","No upstream PR or fork source was modified by this audit."]}
names=["receipt.json","verdict-1.json","verdict-2.json","stock-1.stdout","stock-1.stderr","stock-2.stdout","stock-2.stderr","trusted-inputs.json","staged-library-inputs.json","canonical-checker-tree.stdout"]
packet={"artifact_base64":base64.b64encode(raw).decode(),"files":{name:read(name).decode() for name in names},"summary":summary}
print(json.dumps(summary,indent=2))

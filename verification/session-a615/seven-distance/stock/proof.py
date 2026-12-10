"""Produce exactly the submitted H2 file, ready for the stock tools/check.sh."""
from pathlib import Path
import hashlib, json, re, sys

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE/"monolith"))
from assemble import assemble, source, trim, hash_bytes

problem = "Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2"
solution = """
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  apply Cage70.Twins.join_replay
  · exact fun _ h a => Cage70.Twins.has_start h a
  · intro k
    exact Cage70.TwinSearch.exhaustive (Cage70.Twins.packedSeed k)
      (List.mem_map.mpr ⟨k, by simp, rfl⟩)
"""

def proof():
    body, inputs = assemble()
    body = body.split("#print axioms Cage70.Twins.join_replay")[0]
    for name, src in [
        ("TwinsFinal",source("TwinsFinal")),
        ("TwinReplay",(BASE/"compact/TwinReplay.lean").read_text()),
    ]:
        inputs[name] = hash_bytes(src.encode())
        body += "\n" + trim(name,src)
    body += solution
    for theorem in ("root_with_distant_line", "nonmatching_root_of_collision", "classify_five",
                    "classify_unbased", "has_start", "exhaustive", "OMA.solution"):
        assert re.search(r"^theorem " + re.escape(theorem) + r"\b", body, re.M), theorem
    assert len(body.encode()) <= 512 * 1024, len(body.encode())
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b",body)
    return body,inputs

if __name__=="__main__":
    target = Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd()
    body, inputs = proof()
    name = problem + ".lean"
    (target/name).write_text(body)
    report = dict(
        problem=problem,
        path="proofs/"+name,
        bytes=len(body.encode()),
        source_sha256=hash_bytes(body.encode()),
        git_blob=hashlib.sha1(b"blob " + str(len(body.encode())).encode() + b"\0" + body.encode()).hexdigest(),
        inputs=inputs
    )
    print(name, report["bytes"],report["source_sha256"])
    (target/"assembly.json").write_text(json.dumps(report,indent=2)+"\n")

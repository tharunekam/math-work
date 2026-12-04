"""Reconstruct all 579 accepted proof rows from the actual generated Lean file."""
from pathlib import Path
from hashlib import sha256
import json
import re

BASE = Path(__file__).resolve().parents[1] / "assembled"
D = BASE / "both-hybrid96-bounded-conjunction"
ref = (BASE / "both-hybrid96-clean/proof.lean").read_text()
candidate = (D / "proof.lean").read_text()
head, old = ref.split("namespace FleetCertificate.ForestChunks", 1)
head2, new = candidate.split("namespace FleetCertificate.ForestChunks", 1)
assert head2 == head

# Derive the naming bijection independently from definition order, then read back
# all encoded numbers and require exact equality of every state/vector initializer.
decl = r"^private def (?:u[0-9]+|[ab][0-9]+)(?: : State)? :=.*$"
original_names = [s.split()[2] for s in re.findall(decl, old, re.M)]
new_names = [s.split()[2] for s in re.findall(decl, new, re.M)]
assert len(set(original_names)) == len(set(new_names)) == len(original_names) == len(new_names) == 579
inverse = {}
for before, after in zip(original_names, new_names, strict=True):
    assert after[0] == "u"
    i = after[1:]
    inverse.update({after:before, "v"+i:"c"+before, "e"+i:"h"+before})
renamed = re.sub(r"\b[uve][0-9]+\b", lambda m: inverse[m[0]], new)
renamed = re.sub(r"\b0x[0-9a-f]+\b", lambda m: str(int(m[0], 16)), renamed)
helper = {"cv":"childVector","jn":"join","sg":"singleton","cg":"groupSafe",
          "ck":"checked","fg":"groupOK"}
renamed = re.sub(r"(?<![.\w])("+"|".join(helper)+r")(?![.\w])", lambda m:helper[m[0]],renamed)
states = r"^private def c?[ab][0-9]+(?: : State)? :=.*$"
assert re.findall(states,old,re.M) == re.findall(states,renamed,re.M)
expected = re.findall(r"^private theorem h[ab]\d+ : Safe [ab]\d+ := verifySplit .+$",old,re.M)
got = []
node_count = decisions = split_count = group_count = 0
max_nodes = 0
for h,s,body in re.findall(r"^private abbrev (h[ab]\d+) : Safe ([ab]\d+) := (.+)$",renamed,re.M):
    p={}
    while m := re.match(r"checked fun (p\d+) : (.+?) => ",body):
        vs = m[2].split(" ∧ ")
        cost = 0
        for j,v in enumerate(vs):
            selection = m[1] + ".2"*j + (".1" if j+1<len(vs) else "")
            assert selection not in p
            p[selection] = v
            if v == f"B {s} = some c{s}":
                cost += 1
                split_count += 1
            else:
                z = re.fullmatch(r"groupOK c("+s+r") (\d+) (\d+) (\d+) (\d+)",v)
                assert z
                cost += int(z[4])
                group_count += 1
        assert 0 < cost <= 96
        max_nodes=max(max_nodes,cost);node_count+=cost;decisions+=1
        body=body[m.end():]
    m=re.fullmatch(r"split "+s+r" (.+) (p\d+(?:\.[12])*)",body)
    assert m and p.pop(m[2])==f"B {s} = some c{s}"
    def restore(g):
        canon=p.pop(g[1]); assert canon.startswith("groupOK ")
        return "(verifyGroup "+canon[len("groupOK "):]+")"
    composition=re.sub(r"\(groupSafe (p\d+(?:\.[12])*)\)",restore,m[1])
    assert not p
    got.append(f"private theorem {h} : Safe {s} := verifySplit {s} {composition}")
assert got == expected
end = r"^theorem (?:no383|with281)_initial_absent .+$"
assert re.findall(end,old,re.M) == re.findall(end,renamed,re.M)
assert old[old.index("end FleetCertificate.ForestChunks"):] == renamed[renamed.index("end FleetCertificate.ForestChunks"):]
assert (node_count,decisions,split_count,group_count,max_nodes)==(46792,929,579,1193,96)
report=dict(source_sha256=sha256(candidate.encode()).hexdigest(),clean_ref_sha256=sha256(ref.encode()).hexdigest(),
    bytes=len(candidate.encode()),original_prelude_byte_identical=True,individually_restored_state_and_vector_initializers=1158,
    all_generated_proof_rows_byte_identical_after_reconstruction=True,proof_rows=579,
    concrete_decisions=decisions,primitive_split_equalities=split_count,primitive_opcode_forest_checks=group_count,
    maximum_cost_of_single_decision=max_nodes,total_nodes=node_count,public_root_statements_restored=True,
    final_target_and_composition_byte_identical=True,Lean_executed=False)
(D/"readback-audit.json").write_text(json.dumps(report,indent=2)+"\n");print(json.dumps(report))

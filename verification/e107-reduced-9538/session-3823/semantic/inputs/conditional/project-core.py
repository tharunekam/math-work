"""Rebuild the core-only conditional theorem modules from the original proof bytes."""
from pathlib import Path
import argparse
import hashlib
import json


def sha(data):
    return hashlib.sha256(data).hexdigest()


p = argparse.ArgumentParser()
p.add_argument("source", type=Path, help="V6 proof")
p.add_argument("parent", type=Path, help="registered canonical .lean reduction")
p.add_argument("relation", type=Path, help="Mathlib/Logic/Relation.lean at 0df444a3")
p.add_argument("lookup", type=Path, help="published E107IntegratedReadIndex.lean")
p.add_argument("out", type=Path)
a = p.parse_args()
a.out.mkdir(parents=True, exist_ok=True)
src, parent, relation, lookup = [x.read_bytes() for x in (a.source,a.parent,a.relation,a.lookup)]
assert sha(src) == "aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222"
assert sha(parent) == "b2ffad0e13cbdfc0b702642ce567ec787e6d714599d1b3fcb9b9a642f313adb1"
assert sha(lookup) == "b2a2d65e09cfb6f821f30d081d2fd81ce2f8e9f0c8b870d4643805fd73722683"
assert hashlib.sha1(f"blob {len(relation)}\0".encode()+relation).hexdigest() == "4b990aaa2e420f329785fad2ab7c3f7b0ab73ef5"
def chunk(first,last):
    return b"".join(src.splitlines(keepends=True)[first-1:last])
def sub(s, old, new, n):
    assert s.count(old)==n, old
    return s.replace(old,new)
manifest={}
def put(name, data):
    (a.out/(name+".lean")).write_bytes(data)
    manifest[name] = {"source_sha256":sha(data),"bytes":len(data)}
def audit(*names):
    return b"\n"+b"".join(b"#print axioms "+n.encode()+b"\n" for n in names)
put("E107IntegratedReadIndex", lookup)
h2=parent[parent.index(b"def H2 : Prop :="):parent.index(b"private theorem packet_forces")]
rel=b"".join(relation.splitlines(keepends=True)[331:334])
assert sha(rel)=="c94a847bd398236e103b399664defb141b791364a084c2de74819c3e1e273715"
ns=b"OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1"
put("CoreRegisteredH2", "import Init\n\nnamespace Relation\nuniverse u\nvariable {α : Type u}\n".encode()+rel+
    b'end Relation\n\nlocal notation "'+"ℕ".encode()+b'" => Nat\nnamespace '+ns+b'\n'+h2+b'end '+ns+b'\n\n')
bridge=chunk(7,332)
bridge=sub(bridge,b"abbrev Point := Fin 16",b"",1)
bridge=sub(bridge,b"ab'.trans hb",b"Nat.lt_trans ab' hb",1)
bridge=sub(bridge,b"  by_contra bad",b"  apply Classical.byContradiction\n  intro bad",1)
put("CoreSharedBridge", b"import CoreRegisteredH2\nimport E107IntegratedReadIndex\n\n"+bridge+audit("OMA.E107ReachBridge.target_of_rows"))
put("CoreTraceAndFleet", b"import Init\n\n"+chunk(335,447)+b"\n"+chunk(2738,2973)+b"\n"+chunk(2977,3022)+
    audit("Fleet107.refute","OMA.E107TraceSolver.case_unsat","OMA.E107TraceSolver.valid_more","E107VerifiedSelection.all_selected_append"))
atoms=chunk(450,1454)
start=atoms.index(b"private def entries :")
entries=atoms[start:atoms.index(b"\n\n", start)]
tail=atoms[atoms.index(b"private theorem readIndex ("):]
tail=sub(tail,b"entries[x.index]? = some x := by",b"entries[x.index]? = some x := by\n  change tabRead x = some x",1)
put("CoreAtomValue",b"import CoreSharedBridge\nimport CoreTraceAndFleet\nnamespace OMA.E107ReachCNF\nopen OMA.E107ReachBridge Fleet107\n"+
    entries+b"\n\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\n"+tail+audit("OMA.E107ReachCNF.lookup_value"))
rows=chunk(1457,1714).decode()
for x in ["«omit»","i"]:
    rows=sub(rows,"fin_cases "+x,
             f"rcases {x} with ⟨fourVal, fourBound⟩\n    have fourCases : fourVal = 0 ∨ fourVal = 1 ∨ fourVal = 2 ∨ fourVal = 3 := by omega\n    rcases fourCases with rfl | rfl | rfl | rfl",1)
rows=sub(rows,"tauto","grind",5)
rows=sub(rows,"[literalMask, Nat.testBit_two_pow]","[literalMask]",2)
put("CoreRows",b"import CoreAtomValue\n\n"+rows.encode()+audit("OMA.E107ReachCNF.valid_of_rows"))
put("CoreChoices",b"import Init\n\n"+chunk(1717,2735))
put("CoreFinal",b"import CoreRows\nimport CoreChoices\n\n"+chunk(3024,3404)+audit("target_from_checks")+b"end OMA.E107CompactProof\n")
(a.out/"modules.json").write_text(json.dumps(manifest,indent=2)+"\n")

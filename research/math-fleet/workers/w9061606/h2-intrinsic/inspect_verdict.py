"""Check the official verdict's declaration, target, and axiom audit."""
import json,re,sys
from pathlib import Path
v=json.loads(Path(sys.argv[1]).read_bytes())
file=sys.argv[2]
parent="OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1"
child=parent+"_H2_R1"
expected=("reduction",child+".main",parent+".H2") if file.startswith("reductions/") else ("step","OMA.solution",child+".H1")
assert v["file"]==file and v["ok"] and v["verdict"]=="accepted" and not v["errors"],v
assert (v["type"],v["theorem"],v["target"])==expected,v
audit=re.split(r"^OMA_AUDIT_[a-f0-9]+$",v.get("log",""),flags=re.MULTILINE)[-1].strip()
found=re.findall("'"+re.escape(expected[1])+r"' depends on axioms:\s*\[([^\]]*)\]",audit)
if found:
    assert len(found)==1 and {x.strip() for x in found[0].split(",")}<={"propext","Classical.choice","Quot.sound"},audit
else:
    assert "'"+expected[1]+"' does not depend on any axioms" in audit,audit

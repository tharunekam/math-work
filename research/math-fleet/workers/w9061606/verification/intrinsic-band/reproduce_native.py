"""Recreate the audited focused Lean input from the submission sources and original declarations."""
from pathlib import Path
from hashlib import sha256
import argparse
import json

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    parser.add_argument("parent",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    cert=json.loads((args.packet/"receipt.json").read_bytes())
    header=Path(__file__).with_name("focused-prelude.lean").read_text()
    source=args.parent.read_text()
    namespace="OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1"
    decl=source[source.index("def H2 : Prop :="):source.index("\ntheorem main : H1")]
    parts=[]
    for role in ["reductions","proofs"]:
        info=cert["files"][role]
        data=(args.packet/info["path"]).read_bytes()
        assert sha256(data).hexdigest()==info["sha256"]
        parts.append(data.decode().split("\n\n",1)[1])
    text=(header+"namespace "+namespace+"\n"+decl+"end "+namespace+"\n\n"+
          parts[0]+"\n"+parts[1]+"\n#print axioms "+namespace+"_H2_R1.main\n#print axioms OMA.solution\n")
    assert sha256(text.encode()).hexdigest()==cert["sourceSHA256"]
    args.output.write_text(text)

if __name__=="__main__":
    main()

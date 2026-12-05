"""Cross-check the numeral tables and geometric literal map in the W129 candidate."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re
from assemble import read_certificate

EXPECTED_SOURCE = "10dccb1cc18d51286129e95056e55d21eff4883bc8cb4d30a0778df7c4dcde41"


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("proof",type=Path)
    parser.add_argument("certificate",type=Path)
    args=parser.parse_args()
    raw=args.proof.read_bytes()
    if sha256(raw).hexdigest() != EXPECTED_SOURCE:
        raise ValueError("unexpected source")
    text=raw.decode()
    arrays = {name: [int(value,0) for value in data.split(",") if value]
              for name,data in re.findall(r"^def (lit[A-B0-9]+|physical) : Array Nat := #\[(.*)\]$",text,re.M)}
    atoms,clauses,reasons=read_certificate(args.certificate)
    if arrays["physical"] != atoms:
        raise ValueError("dense-to-geometric variable map mismatch")
    encoded=[n for i in range((len(clauses)+127)//128) for n in arrays["lit"+str(i)]]
    if len(encoded)!=len(clauses):
        raise ValueError("unexpected row count")
    for i,(word,expected) in enumerate(zip(encoded,clauses)):
        row=[]
        while word>1:
            if word % 2==0:
                rank=(word >> 1)%32
                row.append((arrays["litA"][i//256] >> (11*rank))%2048)
                word >>= 6
            elif word % 4==1:
                rank=(word >> 2)%64
                row.append((arrays["litB"][i//256] >> (11*rank))%2048)
                word >>= 8
            else:
                row.append((word >> 2)%2048)
                word >>= 13
        if word!=1 or row!=expected:
            raise ValueError(f"encoded row mismatch at {i}")
    print(json.dumps({"candidate_sha256":EXPECTED_SOURCE,"literal_rows":len(clauses),
        "selected_geometric_inputs":len(clauses)-len(reasons),"learned_rows":len(reasons),
        "geometric_atoms":len(atoms),"explicit_lrat_hints":sum(map(len,reasons)),
        "max_literals_in_row":max(map(len,clauses))},sort_keys=True))

if __name__=="__main__":
    main()

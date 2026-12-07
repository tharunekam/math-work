"""Emit Lean literal blocks for the full finite census' one modular-inverse identity."""
import argparse
import json
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("input",type=Path)
parser.add_argument("out",type=Path)
options=parser.parse_args()
out=options.out
out.mkdir(exist_ok=True,parents=True)
order=[]
artifacts={}
base_header="module\nprelude\npublic import Init.Data.Nat.Bitwise\npublic import Init.Data.Nat.Div.Basic\n@[expose] public section\nnamespace SunA154258.GlobalMenuTrial\n"
footer="\nend SunA154258.GlobalMenuTrial\n"
def file(name,source):
    (out/(name+".lean")).write_text(source+footer)
    order.append(name)
def merge(parts):
    if len(parts)==1:return parts[0]
    cut=len(parts)//2
    left,bits=merge(parts[:cut]);right,rest=merge(parts[cut:])
    return f"(Nat.shiftLeft {left} {rest} + {right})",bits+rest
for source,tag in [("factorial.mpz","Factorial"),("menu-product.mpz","Product"),("factorial-inverse.mpz","Inverse")]:
    # mpz_out_raw has a signed four-byte big-endian length followed by a big-endian magnitude.
    data=(options.input/source).read_bytes()
    length=int.from_bytes(data[:4],"big",signed=True)
    assert length>0 and length==len(data)-4 and data[4]>0
    magnitude=data[4:]
    chunk=4096
    length0=len(magnitude)%chunk or chunk
    chunks=[magnitude[:length0]]+[magnitude[a:a+chunk] for a in range(length0,len(magnitude),chunk)]
    groups=[]
    imports=[]
    for start in range(0,len(chunks),12):
        names=[]
        lines=[]
        module=f"SunGlobal{tag}{start//12:03d}"
        for idx,x in enumerate(chunks[start:start+12],start):
            v=f"v{tag}{idx}"
            # Zero limbs are common at the low end of the factorial.
            value=x.hex().lstrip("0") or "0"
            lines.append(f"def {v} : Nat := 0x{value}")
            names.append((v,8*len(x)))
        expr,width=merge(names)
        g=f"part{tag}{start//12}"
        lines.append(f"def {g} : Nat := {expr}")
        groups.append((g,width));imports.append(module)
        file(module,base_header+"\n\n".join(lines))
    module=f"SunGlobal{tag}";header=base_header.replace("public import Init.Data.Nat.Bitwise","\n".join("public import "+x for x in imports))
    expr,width=merge(groups)
    file(module,header+f"def number{tag} : Nat := {expr}\n")
    artifacts[tag]=dict(bytes=length,groups=len(groups),module=module)
header=base_header.replace("public import Init.Data.Nat.Bitwise","\n".join("public import "+g["module"] for g in artifacts.values()))
file("SunGlobalInverseIdentity",header+"""
set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
theorem inverse_identity : (numberFactorial * numberInverse) % numberProduct = 1 := by decide +kernel
#print axioms inverse_identity
""")
(out/"global-inverse-plan.json").write_text(json.dumps(dict(order=order,objects=artifacts),indent=2)+"\n")
print(len(order),artifacts)

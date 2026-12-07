"""Emit a kernel-reducible Pratt derivation for a shared prime menu or selected primes."""
import argparse
import gzip
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("certificate", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("root", type=int)
parser.add_argument("menus", type=Path)
options = parser.parse_args()
out = options.output
m = options.root
rows = (list(map(int,line.split())) for line in options.menus.read_text().splitlines())
distances = next(row[1:] for row in rows if row[0] == m)
targets = [m,*[m*m-d for d in distances]]
records = {}
with gzip.open(options.certificate, "rt") as file:
    for line in file:
        p,g,*qs = map(int,line.split())
        records[p]=(g,qs)

def small(p):
    x = p-1
    factors = []
    for q in range(2,p):
        while x%q == 0:
            factors.append(q)
            x//=q
    g = next(a for a in range(2,p) if pow(a,p-1,p)==1 and
             all(pow(a,(p-1)//q,p)!=1 for q in factors))
    return g,factors

nodes = set()
def add(p):
    if p in nodes:
        return
    nodes.add(p)
    if p == 2:
        return
    if p <= 97:
        records[p] = small(p)
    for q in records[p][1]:
        add(q)
for target in targets:
    add(target)

namespace = f"SunA154258.Shell{m}.Pratt"
tag = f"SunLucas{m}"
order = []
for start in range(0,len(nodes),12):
    name = tag+f"Group{start//12:02d}"
    prior = order[-1] if order else "LucasDerivation"
    header = f"module\nprelude\npublic import {prior}\n@[expose] public section\nnamespace {namespace}\nopen SunA154258.LucasDerivation SunA154258.FiniteMenu\nset_option maxRecDepth 16000\nset_option maxHeartbeats 12000000\n"
    lines = [header]
    for p in sorted(nodes)[start:start+12]:
        if p==2:
            lines.append("theorem verified_2 : Certified 2 := Certified.two")
            continue
        g,qs = records[p]
        factors = "["+", ".join(map(str,qs))+"]"
        chain = "⟨"+", ".join([f"verified_{q}" for q in qs]+["True.intro"])+"⟩"
        lines.append(f"""theorem verified_{p} : Certified {p} := by
  have known : Every Certified {factors} := {chain}
  exact Certified.lucas {p} {g} {p.bit_length()} {factors}
    (fun _ mem => of_mem known mem) (by decide +kernel)""")
    lines.append("end "+namespace)
    (out/(name+".lean")).write_text("\n\n".join(lines)+"\n")
    order.append(name)
proof = f"SunMenu{m}LucasCoverage"
chain = "⟨"+", ".join([f"Pratt.verified_{p}" for p in targets[1:]]+["True.intro"])+"⟩"
s = f"""module
prelude
public import {order[-1]}
public import SunMenu{m}Coverage
@[expose] public section
namespace SunA154258.Shell{m}
open LucasDerivation FiniteMenu
theorem certified_root : Certified {m} := Pratt.verified_{m}

theorem certified_all_shifts (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2)=f k+f (k+1)) (i j : Nat) (hi : 1<i) (hj : 1<j)
    (eligible : f i%2=1 ∨ f j%2=1) (bound : f i+(f j)^2 ≤ 2*{m}) :
    Below f Certified {m} (f i+(f j)^2) := by
  have known : Every Certified primes := {chain}
  exact all_shifts f z o rec Certified (fun _ h => of_mem known h) i j hi hj eligible bound

#print axioms certified_root
#print axioms certified_all_shifts
end SunA154258.Shell{m}
"""
(out/(proof+".lean")).write_text(s)
order.append(proof)
(out/(tag+"-plan.json")).write_text(json.dumps(dict(root=m,targets=targets,nodes=len(nodes),order=order),indent=2)+"\n")
print(m,len(nodes),len(order))

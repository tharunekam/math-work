"""Link the numerically certified global product to the exact per-root prime menus."""
import argparse, json, math
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("menus",type=Path);p.add_argument("out",type=Path);args=p.parse_args();out=args.out
rows=[]
for line in args.menus.open():
    m,*ds=map(int,line.split())
    rows.append((m,ds,math.prod(m*m-d for d in ds)))
size=32
chunks=[rows[i:i+size] for i in range(0,len(rows),size)]
def start(imports):
    return ("module\nprelude\n"+"".join("public import "+n+"\n" for n in imports)+
            "@[expose] public section\nnamespace SunA154258.MenuProducts\n"+
            "set_option maxRecDepth 32768\nset_option maxHeartbeats 64000000\n")
def write(n,lines):(out/(n+".lean")).write_text(lines+"\nend SunA154258.MenuProducts\n")
def balanced(xs):
    if len(xs)==1:return xs[0]
    mid=len(xs)//2
    return "("+balanced(xs[:mid])+"*"+balanced(xs[mid:])+")"
def seqname(i):return f"SunMenuChunkValues{i//8:03d}"
order=[]
for start_idx in range(0,len(chunks),8):
    n=seqname(start_idx);s=start(["CertifiedMenuRow"])
    for i in range(start_idx,min(start_idx+8,len(chunks))):
        value=math.prod(row[2] for row in chunks[i])
        s+=f"\ndef chunk{i} : Nat := 0x{value:x}\n"
    write(n,s);order.append(n)
n='SunMenuAllProducts';s=start(order)
def node(l,r):
    global s
    if r==l+1:return f"chunk{l}"
    cut=(l+r)//2;a=node(l,cut);b=node(cut,r);n=f"node_{l}_{r}"
    s+=f"\ndef {n} : Nat := {a}*{b}\n"
    s+=f"theorem left_{l}_{r} : {a}∣{n} := Nat.dvd_mul_right _ _\n"
    s+=f"theorem right_{l}_{r} : {b}∣{n} := Nat.dvd_mul_left _ _\n"
    return n
root=node(0,len(chunks))
s+=f"\ndef allProducts : Nat := {root}\n"
write(n,s);order.append(n)
def membership(i):
    l,r=0,len(chunks)
    steps=[]
    while r>l+1:
        cut=(l+r)//2
        if i<cut:steps.append(f"left_{l}_{r}");r=cut
        else:steps.append(f"right_{l}_{r}");l=cut
    expr=steps[0]
    for tok in steps[1:]:expr=f"(Nat.dvd_trans {tok} {expr})"
    return expr
local=[]
for i,group in enumerate(chunks):
    n=f"SunMenuFactorRows{i:03d}";s=start(['SunMenuAllProducts'])
    s+=f"\ntheorem chunk_{i}_divides : chunk{i}∣allProducts := {membership(i)}\n"
    for m,ds,v in group:
        # Per-root weights are small (roughly 2,300 bits). The large product is only computed once.
        s+=f"\ndef weight{m} : Nat := 0x{v:x}\ntheorem weight_{m}_divides : weight{m}∣allProducts :=\n  Nat.dvd_trans (show weight{m}∣chunk{i} by decide +kernel) chunk_{i}_divides\n"
    write(n,s);local.append(n)
n='SunNumericalProductRelation';s=start(['SunMenuAllProducts','SunGlobalProduct'])
s+='\ntheorem all_products_value : allProducts=SunA154258.GlobalMenuTrial.numberProduct := by decide +kernel\n#print axioms all_products_value\n'
write(n,s)
(out/'all-products-plan.json').write_text(json.dumps(dict(roots=len(rows),chunk_roots=size,chunks=len(chunks),order=order,local=local,terminal=n),indent=2)+'\n')
print(len(rows),len(chunks),len(order),len(local))

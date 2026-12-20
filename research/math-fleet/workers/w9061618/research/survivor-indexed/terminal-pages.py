"""Generate independent Lean proofs for every first candidate of a nine-row model."""
import argparse
import gzip
import json
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("packet", type=Path)
p.add_argument("out", type=Path)
options=p.parse_args()
bytes_=options.packet.read_bytes()
packet=json.loads(gzip.decompress(bytes_) if options.packet.suffix==".gz" else bytes_)
out=options.out
out.mkdir(parents=True,exist_ok=True)

def nums(values):
    return "[" + ",".join(map(str,values)) + "]"

def split(items, leaf, branch, empty):
    if not items:
        return empty
    if len(items)==1:
        return leaf(items[0])
    middle=len(items)//2
    return branch(items[middle][0],split(items[:middle],leaf,branch,empty),
                  split(items[middle:],leaf,branch,empty))

def outcome(a):
    if a[0]==-1:
        return "(.smaller)"
    if a[0]==-3:
        return "(.physical "+str(a[1])+")"
    if a[0]==-2:
        return f"(.archive {a[1]} {nums(a[2])})"
    return f"(.five {a[0]})"

def write(name, imports, lines):
    source=("\n".join("import "+i for i in imports)
            +"\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n"
            +"open E19TailCertificate E19TailDecision E19PrunedTail\n"
            +"namespace "+prefix+"\n"+"\n".join(lines)+"\nend "+prefix+"\n")
    (out/(name+".lean")).write_text(source)
    modules.append(name)

prefix="E19"+packet.get("variant","")+"TailModel"+str(packet["index"])
modules=[]
audits={}
archive=sorted(packet["archive"])
leaves=[]
for i,model,code in archive:
    leaves.append(f"private def archive{i} : Archive := .entry {i} {nums(model)} {code} "
                  f"(E19Packed.Fast.quick_sound 13 _ (by decide +kernel))")
tree=split(archive,lambda e:f"archive{e[0]}",lambda k,l,r:f"(.split {k} {l} {r})",".empty")
header=prefix+"Header"
write(header,["E19TailCertificate"],leaves+[
    "def old : List Nat := "+nums(packet["p"]),
    "def table : Archive := "+tree])
children=sorted(packet["tape"])
assert len(children)==len(set(c[0] for c in children))
for start in range(0,len(children),6):
    name=prefix+"Cases"+str(start)
    lines=[]
    for x,one,seconds in children[start:start+6]:
        seconds=sorted(seconds)
        assert len(seconds)==len(set(c[0] for c in seconds))
        expr=split(seconds,lambda e:outcome(e[1]),
                   lambda k,l,r:f"(if y < {k} then {l} else {r})","(.smaller)")
        lines.extend([f"private def seconds{x} (y : Nat) : Outcome := {expr}",
                      f"theorem case{x} : RowFact old {x} :=",
                      f"  certify_row (table := table) (one := {outcome(one)}) "
                      f"(two := seconds{x}) (by decide +kernel)"])
    write(name,[header],lines)
caseModules=modules[1:]
book=split(children,lambda e:f"(.entry {e[0]} case{e[0]})",
           lambda k,l,r:f"(.split {k} {l} {r})",".empty")
write(prefix, [header,*caseModules],[
    "def book : RowBook old := "+book,
    "theorem closed : ClosedTail old := close book (by decide +kernel) (by decide +kernel)",
    "#print axioms closed"])
audits[prefix]=prefix+".closed"
(out/"indexed-rank-10.json").write_text(json.dumps(dict(parents=1,models=len(children),
    edges=sum(len(c[2]) for c in children),modules=modules,audits=audits),indent=2)+"\n")
print(prefix,len(children),"first masks",sum(len(c[2]) for c in children),"second masks")

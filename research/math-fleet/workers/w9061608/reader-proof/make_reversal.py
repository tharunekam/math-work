from hashlib import sha256
from pathlib import Path
import argparse
import re

p=argparse.ArgumentParser()
p.add_argument("original",type=Path)
p.add_argument("window",type=Path)
p.add_argument("output",type=Path)
args=p.parse_args()
def tables(f, expected, name):
    data=f.read_bytes()
    if sha256(data).hexdigest()!=expected:
        raise ValueError("unexpected input "+str(f))
    lines=re.findall(r"(?m)^namespace W402\.LongestPath\.Fixed\.P(\d\d)\s*\n+"
                     r"(private def page \([^)]*\) : Nat :=\n([^\n]+))\n", data.decode())
    if [int(label) for label, _, _ in lines]!=list(range(3,22)):
        raise ValueError("missing page definitions")
    return [(label,definition.replace("def page","def "+name),expression) for label,definition,expression in lines]

old=tables(args.original,"ee798cc234ec461bfe616ca862c34eaa2f72d8f18671c373562e0c6093d3e89e","old")
new=tables(args.window,"2a18386dfc784f810553f06d42f508d3ef456eee6ef856481448d8dde2e92fde","new")
args.output.mkdir(exist_ok=True)
token=re.compile(r"\(if i < (\d+) then|(else)|(\))|(\(0x[\da-f]+ <<< \d+\)|0x[\da-f]+|0)")
def parse(expression):
    ts=list(token.finditer(expression))
    if "".join(expression.split())!="".join("".join(t[0].split()) for t in ts):
        raise ValueError("unknown token")
    def node(i):
        t=ts[i]
        if t[4] is not None:
            m=re.fullmatch(r"\(?(0x[\da-f]+|0)(?: <<< (\d+))?\)?",t[4])
            return int(m[1],0)<<int(m[2] or 0),i+1
        yes, pos=node(i+1)
        assert ts[pos][2]=="else"
        no, end=node(pos+1)
        assert ts[end][3]==")"
        return (t[1], yes, no),end+1
    result,end=node(0)
    assert end==len(ts)
    return result
total=0
def derive(before, after):
    global total
    if isinstance(before,int):
        assert isinstance(after,int)
        assert int.from_bytes(before.to_bytes(512,"little"),"big")==after
        total+=1
        return "(by decide +kernel)"
    assert before[0]==after[0]
    return ("(branch (i < "+before[0]+") "+derive(before[1],after[1])+
            " "+derive(before[2],after[2])+")")
choice="""private theorem branch (p : Prop) [Decidable p] {a b c d : Nat}
    (left : a = flip 9 c) (right : b = flip 9 d) :
    (if p then a else b) = flip 9 (if p then c else d) := by
  split <;> assumption"""
for (label,od,oe),(label2,nd,ne) in zip(old,new):
    assert label==label2
    proof=derive(parse(oe),parse(ne))
    code="\n".join(["import FlipBytes","","namespace PageWindow.Archive.P"+label,"",od,"",nd,"",choice,"",
        "set_option maxRecDepth 12000 in","set_option maxHeartbeats 16000000 in",
        "theorem pages (i : Nat) : new i = flip 9 (old i) := by",
        "  unfold old new","  exact "+proof,"",
        "theorem bit_correct (offset : Nat) : originalBit old offset =",
        "    (if streamBit new offset then 1 else 0) := originalBit_flip old new pages offset","",
        "end PageWindow.Archive.P"+label,"","#print axioms PageWindow.Archive.P"+label+".bit_correct",""])
    (args.output/("P"+label+".lean")).write_text(code)
print(f"{len(old)} paired archives, {total} physical page literals")

"""Repartition one archived first-level Green17 cut while checking every source cutpoint."""

from dataclasses import dataclass
from pathlib import Path
import argparse
import hashlib
import json
import re

STAND_SHA = "e6e7b74fb6ed720a8ceba5b0e8fe2860eb4241524c6e9f44f97c79d9ecbb4474"

@dataclass(frozen=True)
class State:
    red: tuple[int, ...]
    blue: int
    def add_red(self, x):
        mask = self.blue
        for y in self.red:
            a, b = sorted((x, y))
            d = b - a
            if d:
                if d <= a:
                    mask |= 1 << (a - d)
                mask |= 1 << (b + d)
                if d % 2 == 0:
                    mask |= 1 << (a + d // 2)
        return State((x,) + self.red, mask)

@dataclass
class Node:
    state: State
    word: int
    children: list
    size: int

@dataclass(frozen=True)
class Ref:
    name: str
    state: State
    size: int = 1

def pack(words):
    blocks = []
    for start in range(0, len(words), 64):
        v = 1
        for x in reversed(words[start:start+64]):
            v = 8192 * v + x
        blocks.append(hex(v))
    return "[" + ",".join(blocks) + "]"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--chunk", type=int, default=6)
    parser.add_argument("--limit", type=int, default=40)
    args = parser.parse_args()
    stand = args.source.read_bytes()
    if hashlib.sha256(stand).hexdigest() != STAND_SHA:
        raise ValueError("Archived candidate digest mismatch")
    text = stand.decode()
    original = {int(i): State(tuple(map(int, reds.split(","))),int(mask,16)) for i,reds,mask in
        re.findall(r"(?m)^def s(\d+) : State := ⟨\[([^]]+)\],(0x[0-9a-f]+)⟩",text)}
    match = re.search(r"refuteChunk s"+str(args.chunk)+r" \[([^]]*)\] (\[[^]]*\])",text)
    if not match or not 2 <= args.limit <= 400 or len(original) != 221:
        raise ValueError("Unsupported limit, source or chunk ID")
    external_ids = list(map(int,re.findall(r"s(\d+)",match[1])))
    if external_ids:
        raise ValueError("Only independent original cut roots are supported")
    original_packets = [int(x,16) for x in match[2][1:-1].split(",")]
    words = []
    for packet in original_packets:
        while packet >= 8192:
            words.append(packet % 8192)
            packet //= 8192
        if packet != 1:
            raise ValueError("Invalid packed sentinel")
    if pack(words) != match[2]:
        raise ValueError("Packing is not inverse to original source")
    pieces = []
    def emit(root):
        literals, deps = [], []
        def flatten(n):
            if isinstance(n,Ref):
                literals.append(5000 + len(deps))
                deps.append(n)
            else:
                literals.append(n.word)
                for child in n.children:
                    flatten(child)
        flatten(root)
        if root.size != len(literals) or len(literals) > args.limit:
            raise ValueError("Cut partition exceeds the bound")
        name = f"c{args.chunk}r{len(pieces)}"
        names = ["state"+dep.name for dep in deps]
        proofs = ["bad"+dep.name+" hn hp" for dep in deps]
        allbad = "⟨"+",".join(proofs+["trivial"])+"⟩" if deps else "trivial"
        state_literal = "⟨["+ ",".join(map(str,root.state.red))+"],"+hex(root.state.blue)+"⟩"
        pieces.append((name, len(literals),
            f"private def state{name} : State := {state_literal}\n"
            f"private theorem bad{name} {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) : ¬(state{name}.OK f) :=\n"
            f"  refuteChunk state{name} [{','.join(names)}] {pack(literals)} (by decide +kernel) hn hp {allbad}\n"))
        return Ref(name, root.state)
    position = 0
    def visit(state):
        nonlocal position
        w=words[position]
        position+=1
        if 5000 <= w < 8191:
            raise ValueError("Unexpected external cut")
        a,d,k=(261,1,15) if w==8191 else (w%278,1+w//278,17)
        if w!=8191 and not a+16*d<278:
            raise ValueError("Invalid edge")
        cs=[]
        current=state
        for j in range(k):
            x=a+d*j
            if current.blue >> x & 1:
                continue
            cs.append(visit(current.add_red(x)))
            current=State(current.red,current.blue | 1<<x)
        size=1+sum(c.size for c in cs)
        while size>args.limit:
            j=max(range(len(cs)),key=lambda j:cs[j].size)
            old=cs[j]
            if old.size<=1:
                raise ValueError("Cut bound is below node fanout")
            cs[j]=emit(old)
            size-=old.size-1
        return Node(state,w,cs,size)
    final=emit(visit(original[args.chunk]))
    if position != len(words) or final.state != original[args.chunk]:
        raise ValueError("Original tree not consumed exactly")
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    public="GreenHitting.repartitioned"+str(args.chunk)
    first_source=re.search(r"(?m)^def s"+str(args.chunk)+r" : State := [^\n]*",text)[0]
    tail=(f"theorem repartitioned{args.chunk} {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) : ¬(s{args.chunk}.OK f) := bad{final.name} hn hp\n")
    lean=("import PureCut\nnamespace GreenHitting\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 200000\n"+first_source+"\n"+
          "".join(s for _,_,s in pieces)+tail+f"end GreenHitting\n#print axioms {public}\n")
    name=f"Repartitioned{args.chunk:03d}"
    (out/(name+".lean")).write_text(lean)
    receipt={"archive_sha256":STAND_SHA,"original_id":args.chunk,"original_words":len(words),"terminal_cursor":position,"limit":args.limit,
        "subcut_word_counts":[n for _,n,_ in pieces],"generated_source_sha256":hashlib.sha256(lean.encode()).hexdigest(),
        "named_theorem":public,"kernel_verified":False}
    (out/(name+".shape.json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt))

if __name__ == "__main__":
    main()

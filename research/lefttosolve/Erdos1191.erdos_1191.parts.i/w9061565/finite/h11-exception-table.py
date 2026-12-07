"""Build a deterministic static table recovering the lower endpoint of each exceptional difference."""
from collections import deque
from pathlib import Path
import argparse
import random


def generate(marks):
    p, g, mult, rotation = 2011, 3, 1246271, 2211410
    period = p*(p-1)
    undo = pow(mult,-1,period)
    phases = set()
    exceptions = []
    for x in marks:
        a = (x+rotation)*undo
        j = a%(p-1)
        if a%p == pow(g,j,p) and j not in phases:
            phases.add(j)
        else:
            exceptions.append(x)
    ids = {x:k for k,x in enumerate(exceptions)}
    pairs = {}
    for e,idx in ids.items():
        for x in marks:
            if x == e or (x in ids and x<e):
                continue
            z = abs(x-e)
            if z in pairs:
                raise ValueError("Two exceptional pairs have the same difference")
            pairs[z] = (2*idx + int(e>x), min(e,x))
    keys = sorted(pairs)
    q = 2147483647
    width = (len(keys)*13 + 29)//30
    rng = random.Random(1191011)
    for attempt in range(100):
        weights = [(rng.randrange(1,q),rng.randrange(q)) for _ in range(3)]
        def slots(z):
            return [i*width+((a*z+b)%q)%width for i,(a,b) in enumerate(weights)]
        ends = [slots(z) for z in keys]
        n = 3*width
        degrees = [0]*n
        xor_edges = [0]*n
        for edge,vertices in enumerate(ends):
            for v in vertices:
                degrees[v] += 1
                xor_edges[v] ^= edge
        queue = deque(i for i,d in enumerate(degrees) if d == 1)
        peeled = []
        while queue:
            vertex = queue.popleft()
            if degrees[vertex] != 1:
                continue
            edge = xor_edges[vertex]
            peeled.append((vertex,edge))
            for v in ends[edge]:
                degrees[v] -= 1
                xor_edges[v] ^= edge
                if degrees[v] == 1:
                    queue.append(v)
        if len(peeled) == len(keys):
            break
    else:
        raise RuntimeError("No complete peeling order")
    labels = [0]*n
    for v,edge in reversed(peeled):
        a,b,c = ends[edge]
        labels[v] = pairs[keys[edge]][0] ^ labels[a] ^ labels[b] ^ labels[c]
    for z,(target,lower) in pairs.items():
        a,b,c = slots(z)
        tag = labels[a] ^ labels[b] ^ labels[c]
        e = exceptions[tag//2]
        if tag != target or (e-z if tag%2 else e) != lower:
            raise ValueError("Static lookup failed")
    return exceptions,q,width,weights,labels


def lean_array(data):
    return "#[" + ",".join(map(str,data)) + "]"


def render(marks, proof_tail):
    exc,q,width,weights,labels = generate(marks)
    # Each packed natural holds sixteen seven-bit unsigned labels.
    words = [sum(b << (7*i) for i,b in enumerate(labels[j:j+16]))
             for j in range(0,len(labels),16)]
    blocks = [lean_array(words[j:j+128]) for j in range(0,len(words),128)]
    lines = ["import H11Obstruction", "", "namespace H11ExceptionalDifferences", "",
             "open H11Obstruction (mark)", "",
             "set_option maxRecDepth 32000", "set_option maxHeartbeats 24000000", "",
             "def exceptional : Array Nat := " + lean_array(exc),
             *[f"private def words{i} : Array Nat := {block}" for i,block in enumerate(blocks)],
             "private def bits : Array (Array Nat) := #[" + ",".join(f"words{i}" for i in range(len(blocks))) + "]", "",
             "private def label (s : Nat) : Nat :=",
             "  (((bits[s / 2048]!)[s / 16 % 128]! >>> (7 * (s % 16))) % 128)", "",
             "private def tag (z : Nat) : Nat :="]
    hashes = [f"label ({i*width} + (({a}*z+{b})%{q})%{width})" for i,(a,b) in enumerate(weights)]
    lines.append("  " + " ^^^ ".join(hashes))
    return "\n".join(lines)+"\n"+proof_tail


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["marks","tail","output"]:
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    args.output.write_text(render(list(map(int,args.marks.read_text().split())),
                                  args.tail.read_text()))

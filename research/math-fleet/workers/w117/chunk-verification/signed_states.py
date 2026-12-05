"""Extract the exact signed coordinate description for every archived Green17 cut state."""
from pathlib import Path
import re
import json
import hashlib
import sys
source, directory = map(Path,sys.argv[1:])
data=source.read_bytes()
if hashlib.sha256(data).hexdigest()!="e6e7b74fb6ed720a8ceba5b0e8fe2860eb4241524c6e9f44f97c79d9ecbb4474":
    raise ValueError("Original input SHA-256 differs")
states=re.findall(r"(?m)^def s(\d+) : State := ⟨\[([^]]*)\],(0x[0-9a-f]+)⟩",data.decode())
if [int(q[0]) for q in states]!=list(range(221)):
    raise ValueError("Expected 221 ordered input states")
directory.mkdir(parents=True,exist_ok=True)
rows=[]
pieces=["import GreenStates\nimport SignedOfCut\nnamespace GreenHitting\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 200000\n"]
def natlist(xs):
    return "["+",".join(map(str,xs))+"]"
for num,raw,raw_blue in states:
    n=int(num); stack=list(map(int,raw.split(","))); blue=int(raw_blue,16)
    if stack[-1]!=278:
        raise ValueError("Missing initial red coordinate")
    reds=list(reversed(stack[:-1])); implied=(1<<276)|(1<<277); prefix=[278]
    for x in reds:
        for y in prefix:
            a,b=sorted((x,y));d=b-a
            if d==0:continue
            if d<=a:implied|=1<<(a-d)
            implied|=1<<(b+d)
            if d%2==0:implied|=1<<(a+d//2)
        prefix.append(x)
    if implied & ~blue:
        raise ValueError(f"Cut {n} omits a forced blue cell")
    delta=blue & ~implied
    extras=[i for i in range(delta.bit_length()) if (delta>>i)&1]
    if any(x>=278 for x in extras+reds):
        raise ValueError("Signed coordinates outside the original CNF")
    r,b=natlist(reds),natlist(extras)
    rows.append({"cut":n,"assumed_red":reds,"disjunctive_red":extras,"logical_condition":"A proved badness theorem for this cut is required."})
    pieces.append(f"theorem signedState{n} : same (({b} : List Nat).foldl blue (assumeRed {r})) s{n} = true := by decide +kernel\n")
    pieces.append(f"theorem signedConsequence{n} {{f : Nat → Bool}} (hn : NoTriple f) (hi : initial.OK f) (hbad : ¬s{n}.OK f) (hr : ∀ x ∈ ({r} : List Nat), f x = true) : ∃ y ∈ ({b} : List Nat), f y = true := signedOfCut hn hi s{n} _ _ signedState{n} hbad hr\n")
pieces.append("end GreenHitting\n#print axioms GreenHitting.signedConsequence6\n#print axioms GreenHitting.signedConsequence220\n")
(directory/"AllSignedStates.lean").write_text("".join(pieces))
(directory/"signed-coordinates.json").write_text(json.dumps(rows,separators=(",",":"))+"\n")

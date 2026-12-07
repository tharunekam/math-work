"""Emit genuine sparse partial assignments and their existential physical witnesses."""
from hashlib import sha256
import json
from pathlib import Path
import sys

def pack(digits, base):
    return sum(value*base**j for j,value in enumerate(digits))

def make(bank_path, models_path, out):
    encoded = bank_path.read_bytes()
    assert sha256(encoded).hexdigest() == "c054241f7601a9091ece6b61e9cd00b500120da77e01ecccd76f0d14fe0459f9"
    banks = {r["id"]:r["selected"] for r in json.loads(encoded)}
    raw = models_path.read_bytes()
    assert sha256(raw).hexdigest() == "896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e"
    catalogue = {int(i):(status,int(n),tuple(map(int,w))) for i,status,n,w in (line.split() for line in raw.decode().splitlines())}
    known = [62,69,85,87,95,98,143,144,145,158,182,218,223,231,234,235,240,252,552,3994]
    for root in [i for i,(f,n,_) in catalogue.items() if f=="K" and n==8]:
        cubes = banks.get(root,[])
        source = ["module","prelude","public import StarCube","public import StarBank"+str(root),"public section",
                  "namespace Erdos132.StarGenerated.R"+str(root),"open Erdos132.StarCube",
                  "set_option maxRecDepth 120000","set_option maxHeartbeats 0",
                  "@[expose] def rootWord : Nat := "+str(pack(catalogue[root][2],4)),
                  "@[expose] def evidence : Array Evidence := #["]
        vals=[]
        for cube in cubes:
            tag,*witness=cube["witness"]
            if tag==0:
                vals.append("  .circle "+str(pack(witness,16)))
            else:
                n=catalogue[tag][1]
                vals.append("  .obstruction "+str(known.index(tag))+" "+str(pack(witness[:n],16))+" "+str(pack(witness[n:],8)))
        source.append(",\n".join(vals)+"]")
        source.extend(["theorem valid : ∀ i : Fin bank.size, Valid rootWord bank[i.val] evidence[i.val]! := by decide +kernel",
                       "end Erdos132.StarGenerated.R"+str(root),"#print axioms Erdos132.StarGenerated.R"+str(root)+".valid",""])
        (out/("StarWitness"+str(root)+".lean")).write_text("\n".join(source))
if __name__=="__main__": make(*map(Path,sys.argv[1:]))

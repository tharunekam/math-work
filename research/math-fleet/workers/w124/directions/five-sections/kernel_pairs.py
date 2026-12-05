"""Prove ambient pair uniqueness with small independently reducible mask steps."""
from math import ceil
from pathlib import Path
from itertools import combinations
import argparse
from sections_lean import HEADER

def gen(folder,output):
    rows=[list(map(int,l.split())) for l in (folder/'ambient-lines.txt').read_text().splitlines()]
    # Use identical concatenation order as the companion external-sections proof.
    import json
    if (folder/'external-planes.txt').exists():
        ext=[list(map(int,s.split())) for s in (folder/'external-planes.txt').read_text().splitlines()]
    else:
        ext=[sorted(2*abs(d)-1+(d<0) for d in sec) for sec in json.loads((folder/'sections.json').read_text())]
    allrows={tuple(r) for r in rows}
    ordered=[r for xs in ext for r in combinations(xs,3) if r in allrows]
    ordered+=sorted(allrows-set(ordered))
    assert len(ordered)==len(rows)
    rows=list(map(list,ordered))
    src=HEADER.split('structure Plane')[0].replace('SignedPlanes','AmbientPairs')
    src+="""
def advance : Nat → List Nat → Nat
  | used, [] => used
  | used, k :: ks => advance (used ||| (1 <<< k)) ks

theorem insert_append (used : Nat) (a b : List Nat) :
    insertCodes used (a ++ b) = (insertCodes used a && insertCodes (advance used a) b) := by
  induction a generalizing used with
  | nil => simp [insertCodes,advance]
  | cons k ks ih =>
    simp only [List.cons_append, insertCodes, advance, ih]
    cases used.testBit k <;> simp

def validLine (r : List Nat) : Bool :=
  r.length == 3 && increasing r && r.all (fun x => decide (x ≤ 132))
"""
    chunkSize=42
    n=ceil(len(rows)/chunkSize)
    used=0
    for i in range(n):
        chunk=rows[i*chunkSize:(i+1)*chunkSize]
        src+='\ndef data'+str(i)+' : List (List Nat) := [\n  '+',\n  '.join(str(x) for x in chunk)+'\n]\n'
        before=used
        for r in chunk:
            for x,y in combinations(r,2):
                k=134*x+y
                assert not (used>>k)&1
                used|=1<<k
        if i==0:src+='def mask0 : Nat := 0\n'
        src+=f'def mask{i+1} : Nat := {hex(used)}\n'
        src+=f'theorem chunk{i} : insertCodes mask{i} (data{i}.flatMap codes) = true ∧ advance mask{i} (data{i}.flatMap codes) = mask{i+1} ∧ data{i}.all validLine = true := by decide +kernel\n'
    src+=f'\ndef suffix{n} : List (List Nat) := []\ntheorem safe{n} : insertCodes mask{n} (suffix{n}.flatMap codes) = true := rfl\n'
    src+=f'theorem wellFormed{n} : suffix{n}.all validLine = true := rfl\n'
    for i in reversed(range(n)):
        src+=f'def suffix{i} := data{i} ++ suffix{i+1}\n'
        src+=f'theorem safe{i} : insertCodes mask{i} (suffix{i}.flatMap codes) = true := by\n  rw [suffix{i},List.flatMap_append,insert_append,chunk{i}.1,chunk{i}.2.1,safe{i+1}]\n  rfl\n'
        src+=f'theorem wellFormed{i} : suffix{i}.all validLine = true := by\n  simp [suffix{i},chunk{i}.2.2,wellFormed{i+1}]\n'
    src+='abbrev ambient := suffix0\n'
    src+=f'theorem size : ambient.length = {len(rows)} ∧ (ambient.flatMap codes).length = {3*len(rows)} := by decide +kernel\n'
    src+='theorem noRepeatedPair : (ambient.flatMap codes).Nodup := (insertCodes_sound _ 0 safe0).1\n#print axioms size\n#print axioms noRepeatedPair\n#print axioms wellFormed0\nend MO460505.AmbientPairs\n'
    output.write_text(src)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('model',type=Path);p.add_argument('dest',type=Path)
    args=p.parse_args();gen(args.model,args.dest)

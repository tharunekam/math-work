"""Emit a tiny-domain E173 class where maximum link degrees already bound the fork slack."""
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json

def main():
    ap=argparse.ArgumentParser()
    for key in ['skeletons','orientations','output']:ap.add_argument(key,type=Path)
    a=ap.parse_args()
    ix=42;n=13;target=97;word=a.skeletons.read_text().splitlines()[ix]
    H={t for t,b in zip(combinations(range(n),3),word,strict=True) if b=='1'}
    assert len(H)==173
    witnesses=[[int(v) for v in r.split()][1:] for r in a.orientations.read_text().splitlines() if int(r.split()[0])==ix]
    assert len(witnesses)==1
    links=[[sum(1<<k for k in range(n) if tuple(sorted((i,j,k))) in H) for j in range(n)]for i in range(n)]
    legal=[]
    for i in range(n):
        candidates=[0]
        for j in range(n):
            if i==j:continue
            candidates.extend([mask|1<<j for mask in candidates if not(links[i][j]&mask)])
        legal.append(candidates)
    F=lambda mask:mask.bit_count()*(mask.bit_count()-1)//2
    cap=[max(map(F,b)) for b in legal]
    slack=sum(cap)-target
    D=[[s for s in b if F(s)+slack>=c] for b,c in zip(legal,cap)]
    order=sorted(range(n),key=lambda i:(len(D[i]),i))
    count=0;visits=0
    def run(k,ds,need):
        nonlocal visits,count
        visits+=1
        if k==n:
            count+=need<=0
            return
        todo=order[k:]
        if need>sum(max([0]+[F(r) for r in ds[i]]) for i in todo):return
        i=order[k]
        for s in ds[i]:
            rest=[([t for t in d if not(t>>i&1)] if s>>j&1 else d) for j,d in enumerate(ds)]
            run(k+1,rest,need-F(s))
    run(0,D,target);assert count==1
    names='FleetHelpers.DirectedClass42'
    def ls(seq):return '['+','.join(map(str,seq))+']'
    def fs(mask):return '{'+','.join(str(i) for i in range(n) if mask>>i&1)+'}'
    def maprows(rows):return ls(fs(r) for r in rows)
    s='''import FleetHelpers.DirectedRowCensus

namespace FleetHelpers.DirectedClass42
open FleetHelpers.DirectedRowCensus
set_option maxRecDepth 200000
set_option maxHeartbeats 0
abbrev V := Fin 13
'''
    s+='\ndef links : List (List Nat) := '+ls(ls(row) for row in links)+'\n'
    s+='def ordinary (i j k : V) : Bool := ((links.getD i.val []).getD j.val 0).testBit k.val\n'
    s+='def order : List V := '+ls(order)+'\n'
    s+='def cap (i : V) : ℕ := ('+ls(cap)+' : List ℕ).getD i.val 0\n'
    s+='def options : List (List (Finset V)) := [\n  '+',\n  '.join(maprows(b) for b in D)+']\n'
    s+='def dom (i : V) : List (Finset V) := options.getD i.val []\n'
    s+='def accepted : List (Finset V) := '+maprows(witnesses[0][i] for i in order)+'\n'
    s+='def witness (i : V) : Finset V := ('+maprows(witnesses[0])+' : List (Finset V)).getD i.val ∅\n'
    s+='''def pivot (_ : List V) (_ : Domains V) : Option (V×V) := none

theorem order_complete (i : V) : i∈order := by fin_cases i <;> decide +kernel
theorem budget : capSum order cap ≤ 97+1 := by decide +kernel
theorem local_checked (i : V) :
    (independentRows (ordinary i) (order.filter (fun j=>decide (j≠i)))).all
      (fun s=>decide (forks s≤cap i ∧ (cap i≤forks s+1 → s∈dom i)))=true := by
  fin_cases i <;> decide +kernel

theorem global_checked :
    (enumerate pivot 0 order dom 97).all
      (fun s=>decide (s∈([accepted] : List (List (Finset V)))))=true := by decide +kernel

/-- Any admissible 97-fork orientation of this ordinary class is the unique
listed orientation in the chosen source order. -/
theorem complete (r : V→Finset V) (asym : ∀ i j,j∈r i → i∉r j)
    (free : ∀ i j k,j∈r i → k∈r i → ordinary i j k=false)
    (enough : 97≤score order r) : order.map r=accepted := by
  simpa using certified_ordinary order ordinary order_complete dom cap 97 1 budget
    local_checked pivot 0 [accepted] global_checked r asym free enough

theorem witness_valid :
    (∀ i j : V,j∈witness i → i∉witness j) ∧
    (∀ i j k : V,j∈witness i → k∈witness i → ordinary i j k=false) ∧
    score order witness=98 ∧ order.map witness=accepted := by decide +kernel

end FleetHelpers.DirectedClass42
'''
    a.output.write_text(s)
    print(json.dumps({'ordinary_index':ix,'input_sha256':hashlib.sha256(a.skeletons.read_bytes()).hexdigest(),
        'linked_ordinary_sha256':hashlib.sha256(word.encode()).hexdigest(),'fork_threshold':target,
        'fork_caps':cap,'slack':slack,'legal_row_sizes':list(map(len,legal)),'retained_row_sizes':list(map(len,D)),
        'source_order':order,'nodes':visits,'orientations':count,'witness_forks':sum(map(F,witnesses[0]))},indent=2))
if __name__=='__main__':main()

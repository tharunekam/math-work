"""Materialize an ambient packing with its disjoint external planes as a Lean witness."""
from pathlib import Path
import argparse
from itertools import combinations

HEADER = """import Std
/-! Explicit ambient lines on 133 points, with their disjoint external Steiner
planes. The ambient line list is assembled from the displayed external systems
and all remaining triples. Every ambient point pair occurs at most once. -/
set_option Elab.async false
set_option maxRecDepth 150000
set_option maxHeartbeats 0
namespace MO460505.SignedPlanes

def codes : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (fun y => 134*x+y) ++ codes xs

def increasingAfter (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (prev < x) && increasingAfter x xs

def increasing : List Nat → Bool
  | [] => true
  | x :: xs => increasingAfter x xs

def insertCodes (used : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => !used.testBit k && insertCodes (used ||| (1 <<< k)) ks

theorem insertCodes_sound (keys : List Nat) (used : Nat) (h : insertCodes used keys = true) :
    keys.Nodup ∧ ∀ k ∈ keys, used.testBit k = false := by
  induction keys generalizing used with
  | nil => simp
  | cons k ks ih =>
    simp only [insertCodes, Bool.and_eq_true] at h
    obtain ⟨hn, excludes⟩ := ih _ h.2
    have fresh : used.testBit k = false := by
      cases hb : used.testBit k <;> simp_all
    have absent : k ∉ ks := by
      intro hk
      have impossible := excludes k hk
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at impossible
      simp at impossible
    refine ⟨List.nodup_cons.mpr ⟨absent, hn⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hhead | htail
    · simpa [hhead] using fresh
    · have bits := excludes x htail
      rw [Nat.testBit_or] at bits
      exact (Bool.or_eq_false_iff.mp bits).1

structure Plane where
  points : List Nat
  triples : List (List Nat)

def validTriple (t : List Nat) : Bool :=
  t.length == 3 && increasing t && t.all (fun x => decide (x ≤ 132))

def closedPlane (p : Plane) : Bool :=
  let pairs := p.triples.flatMap codes
  p.points.length == 13 && increasing p.points && p.triples.length == 26 &&
    p.triples.all (fun r => r.all (fun x => p.points.any (fun y => y == x))) &&
    (codes p.points).all (fun k => pairs.any (fun j => k == j))

def disjoint : List Plane → Bool
  | [] => true
  | p :: ps => ps.all (fun q => p.points.all (fun x => !(q.points.any (fun y => y == x)))) && disjoint ps
"""
def gen(folder,output):
    from json import loads
    table=folder/'ambient-lines.txt'
    lines={tuple(map(int,s.split())) for s in table.read_text().splitlines()}
    if (folder/'external-planes.txt').exists():
        ext=[tuple(map(int,s.split())) for s in (folder/'external-planes.txt').read_text().splitlines()]
    else:
        ext=[tuple(sorted(2*abs(d)-1+(d<0) for d in sec)) for sec in loads((folder/'sections.json').read_text())]
    text=HEADER
    groups=[];seen=set();order=[]
    for i,pts in enumerate(ext):
        xs=[r for r in combinations(pts,3) if r in lines]
        assert len(xs)==26 and not seen.intersection(xs)
        seen.update(xs); order.extend(xs)
        n='section'+str(i);groups.append(n)
        text+='\ndef '+n+' : Plane := ⟨'+str(list(pts))+', '+str(list(map(list,xs)))+'⟩\n'
    rest=sorted(lines-seen)
    text+='\ndef external : List Plane := ['+', '.join(groups)+']\n'
    text+='\ndef remaining : List (List Nat) := [\n  '+',\n  '.join(str(list(r)) for r in rest)+'\n]\n'
    text+='\ndef ambient : List (List Nat) := external.flatMap Plane.triples ++ remaining\n'
    text+='\ntheorem signedLinesInAmbient (p : Plane) (hp : p ∈ external) (row : List Nat) (hr : row ∈ p.triples) : row ∈ ambient := by\n  apply List.mem_append_left\n  exact List.mem_flatMap.mpr ⟨p,hp,hr⟩\n'
    text+=f'\ntheorem externalSystems : external.length = {len(ext)} ∧ external.all closedPlane = true ∧ disjoint external = true := by decide +kernel\n'
    text+='#print axioms signedLinesInAmbient\n#print axioms externalSystems\nend MO460505.SignedPlanes\n'
    output.write_text(text)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('model',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();gen(a.model,a.out)

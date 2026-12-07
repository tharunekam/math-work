from pathlib import Path
from itertools import combinations
import argparse,json
ap=argparse.ArgumentParser()
ap.add_argument('input',type=Path);ap.add_argument('output',type=Path)
args=ap.parse_args();root=args.output;root.mkdir(exist_ok=True)
idx,center,mask,word=args.input.read_text().splitlines()[0].split();idx,center,mask=map(int,(idx,center,mask));n=15
alltriples=list(combinations(range(n),3));original={t for t,b in zip(alltriples,word,strict=True)if b=='1'}
O=[i for i in range(n)if mask>>i&1]
bad=[t for t in original if center in t and all(j==center or j in O for j in t)]
assert len(bad)==1 and len(O)==7 and center not in O and len(original)==273
H=original-{bad[0]}
assert len(H)==272 and all(any(t not in H for t in combinations(q,3))for q in combinations(range(n),4))
assert all(tuple(sorted((center,a,b)))not in H for a,b in combinations(O,2))
links=[[sum(1<<k for k in range(n)if tuple(sorted((i,j,k))) in H)for j in range(n)]for i in range(n)]
def syntax(x):return str(x).replace(' ','')
lean='''import Mathlib.Tactic

namespace FleetHelpers.Marked272Example
abbrev V := Fin 15
def links : List (List ℕ) := '''+syntax(links)+'''
def edge (i j k : V) : Bool := ((links.getD i.val []).getD j.val 0).testBit k.val
def centre : V := '''+str(center)+'''
def destinations : Finset V := {'''+','.join(map(str,O))+'''}
def labels : List V := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def increasing : List (V×V×V) := labels.flatMap (fun i=>(labels.filter (fun j=>decide (i<j))).flatMap
  (fun j=>(labels.filter (fun k=>decide (j<k))).map (fun k=>(i,j,k))))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem edge_count : (increasing.filter (fun (i,j,k)=>edge i j k)).length=272 := by decide +kernel
theorem symmetric : ∀ i j k : V,edge i j k=edge j i k ∧ edge i j k=edge i k j := by decide +kernel
theorem distinct : ∀ i j k : V,edge i j k=true → i≠j ∧ j≠k ∧ i≠k := by decide +kernel
theorem tetrahedron_free : ∀ a b c d : V,a<b → b<c → c<d →
    ¬(edge a b c=true ∧ edge a b d=true ∧ edge a c d=true ∧ edge b c d=true) := by decide +kernel
theorem marked_card : destinations.card=7 ∧ centre∉destinations := by decide +kernel
theorem independent : ∀ a∈destinations,∀ b∈destinations,edge centre a b=false := by decide +kernel

end FleetHelpers.Marked272Example
'''
(root/'Marked272Example.lean').write_text(lean)
(root/'example.json').write_text(json.dumps(dict(fifteen_point_E273_index=idx,source_ordinary_word=word,deleted_triple=bad[0],centre=center,destinations=O,ordinary_word=''.join('1'if t in H else'0'for t in alltriples),edge_count=len(H),tetrahedra=0,marked_induced_link_edges=0),indent=2)+'\n')

from pathlib import Path
from emit_level import load
mods=load();lines=['module','public import CoverageCore','public section','','namespace Erdos132.Coverage.NineSpectra','open Erdos132.Coverage','', '''@[expose] def edge (n code a b : Nat) : Nat := (code / 4^(edgePos n (min a b) (max a b))) % 4

@[expose] def spectrum (n code : Nat) : List Nat := (List.range 4).map fun c =>
  ((List.range n).flatMap fun a => (List.range n).filter fun b => a < b && edge n code a b == c).length

@[expose] def degree (n code v c : Nat) : Nat :=
  ((List.range n).filter fun u => u != v && edge n code u v == c).length
'''];cases=[];regular=None
for i,(n,k,code) in enumerate(mods):
 if n!=9 or not k:continue
 row=[(code>>(2*j))&3 for j in range(36)];hist=[row.count(j) for j in range(4)];cases.append((i,code,hist));lines.append(f'@[expose] def model{i} : Nat := {code}')
 if hist==[9]*4: regular=i
lines+=['','theorem model_spectra :']
for ii,(i,code,hist) in enumerate(cases):
 lines.append(f'    spectrum 9 model{i} = {hist}'+(' ∧' if ii<len(cases)-1 else ' := by decide'))
lines+=['',f'theorem regular_degrees : ∀ v : Fin 9, ∀ c : Fin 4, degree 9 model{regular} v.val c.val = 2 := by decide','', '#print axioms model_spectra','#print axioms regular_degrees','end Erdos132.Coverage.NineSpectra'];Path('CoverageNineSpectra.lean').write_text('\n'.join(lines)+'\n');print([(i,h) for i,_,h in cases])

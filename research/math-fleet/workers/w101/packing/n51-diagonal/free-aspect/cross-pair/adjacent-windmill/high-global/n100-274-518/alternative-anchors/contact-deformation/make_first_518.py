"""Generate the first distinct-label 518-square certificate from actual integer coordinates."""
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
source=p.parent/'w101-contact/first-distinct-518.json';g=json.loads(source.read_bytes());tiles=sorted(g['tiles']);side=g['side']
assert side==518 and len(tiles)==19
cells=bytearray(side*side)
for k,x,y,w,h in tiles:
 assert sorted([w,h])==[k,k+1] and 0<=x<=side-w and 0<=y<=side-h
 for yy in range(y,y+h):
  n=side*yy+x;assert not any(cells[n:n+w]);cells[n:n+w]=b'\1'*w
assert all(cells)
labels=[k for k,*_ in tiles];assert labels==g['labels']==sorted(set(labels))
src='''import W101Tables

/-! An explicit 518 by 518 square with 19 distinct oblong labels. -/
namespace W101.FirstDistinct518
open OblongCertificate W101Shelf OMA.S_mo_314229

def keys : List ℕ := '''+str(labels)+'''
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
'''+''.join(f'  | {k} => ⟨0, {x}, {y}, {str(w==k).lower()}⟩\n' for k,x,y,w,h in tiles)+'''  | _ => ⟨0, 0, 0, false⟩

def bounded (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ 518 ∧
    (row k).y + ht k (row k).upright ≤ 518)

def separate (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

set_option maxRecDepth 20000 in
theorem bounds_checked : keys.all bounded = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem separation_checked : keys.all (fun k => keys.all (separate k)) = true := by decide +kernel

set_option maxRecDepth 20000 in
def packing : Packing labels 518 518 where
  x := fun k => (row k).x
  y := fun k => (row k).y
  r := fun k => (row k).upright
  bounds := by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp bounds_checked k (List.mem_toFinset.mp hk))
  sep := by
    intro k hk l hl hne
    have h := List.all_eq_true.mp separation_checked k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separate at v
    exact (of_decide_eq_true v).resolve_left hne
  area := by decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 518) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

#print axioms packing
#print axioms tiles

end W101.FirstDistinct518
'''
(p/'FirstDistinct518.lean').write_text(src)
(p/'NativeFirstDistinct518.lean').write_text('module\npublic import W101Tables\n\n@[expose] public section\n'+src.split('\n',1)[1])
print(len(cells),sum(cells),hashlib.sha256(src.encode()).hexdigest(),flush=True)

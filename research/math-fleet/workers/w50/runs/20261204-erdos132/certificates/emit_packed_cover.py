"""Pack every conflict set into 13-bit model IDs and emit a kernel-checked occurrence."""
import argparse
import json
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__);p.add_argument('input',type=Path);p.add_argument('selected',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
rows=[list(map(int,l.split()))for l in a.input.read_text().splitlines()]
obj=json.loads(a.selected.read_text());ids=set(obj.get('chosen_ids',obj.get('ids')))
values=[]
for row in rows:
    if not row or set(row)-set(range(8192)):raise ValueError('row outside 13-bit global model range')
    pos=next(i for i,c in enumerate(row) if c in ids)
    code=sum(i<<(13*j) for j,i in enumerate(row))
    if [(code>>(13*j))&8191 for j in range(len(row))]!=row:raise ValueError('packing error')
    values.append(f'⟨{len(row)}, {code}, {pos}⟩')
pre='''module
public import Init
public section
set_option maxRecDepth 6000
namespace Erdos132.Coverage.PackedHittingSet

structure Row where
  size : Nat
  labels : Nat
  chosen : Nat

@[expose] def label (r : Row) (i : Nat) : Nat := (r.labels >>> (13*i)) % 8192

@[expose] def selected (i : Nat) : Bool :=
  match i with
'''
lines=[pre,*[f'  | {i} => true' for i in sorted(ids)],'  | _ => false','''
@[expose] def check (r : Row) : Bool := decide (r.chosen < r.size) && selected (label r r.chosen)

theorem sound (r : Row) (h : check r = true) :
    ∃ i : Fin r.size, selected (label r i.val) = true := by
  obtain ⟨bound, hit⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨⟨r.chosen, of_decide_eq_true bound⟩,hit⟩
''']
page_names=[]
for number,first in enumerate(range(0,len(rows),16)):
    page=f'page{number}';page_names.append(page);lits=',\n  '.join(values[first:first+16]);lines += [f'@[expose] def {page} : List Row := [\n  {lits}]',f'theorem ok{number} : {page}.all check = true := by decide','']
lines += ['@[expose] def pages : List (List Row) := ['+', '.join(page_names)+']','',
          'theorem all_checked : pages.all (fun p => p.all check) = true := by',
          '  simp only [pages, List.all_cons, List.all_nil, '+', '.join('ok'+str(i) for i in range(len(page_names)))+', Bool.and_self]','',
          '''theorem covers_all_constraints {p : List Row} (hp : p ∈ pages) {r : Row} (hr : r ∈ p) :
    ∃ i : Fin r.size, selected (label r i.val) = true :=
  sound r ((List.all_eq_true.mp ((List.all_eq_true.mp all_checked) p hp)) r hr)

end Erdos132.Coverage.PackedHittingSet

#print axioms Erdos132.Coverage.PackedHittingSet.covers_all_constraints''']
a.out.write_text('\n'.join(lines)+'\n')

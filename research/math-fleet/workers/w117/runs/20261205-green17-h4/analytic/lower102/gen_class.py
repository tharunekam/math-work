"""Finite classification of the three offsets in a sparse 51-cell half."""
from pathlib import Path
from certify_halves import admissible,ls,rows
cases=admissible()
inside=[(a,d,m) for a,d,m in rows if a+16*d<51]
def hint(x,y,z):
    if x+z==2*y:return 0
    ss=[x,y,z]
    if ss in cases:return 1
    bits=sum(1<<n for n in ss)
    for a,d,m in inside:
        if not(m&bits):return 39+(d-1)*51+a
    raise AssertionError(ss)
tab=[[hint(x,y+17,z+34) for y in range(17) for z in range(17)] for x in range(17)]
base=['import LowerPack','','namespace Green17Lower102','',f'def patterns : List (List Nat) := [{",".join(ls(ss) for ss in cases)}]','']
for x,t in enumerate(tab):
    base.append(f'private def hints{x} : Array Nat := #{ls(t)}')
base+=['','def which : Nat → Array Nat']+[f'  | {x} => hints{x}' for x in range(17)]+['  | _ => #[]','',
'''def certified (x y z code : Nat) : Bool :=
  if code = 0 then middle x y z
  else if code = 1 then patterns.contains [x,y,z]
  else
    let a := (code-39)%51
    let d := (code-39)/51+1
    decide (a+16*d < 51) && (row a d).all (fun j => !([x,y,z].contains j))

def entry (x y z : Nat) : Bool :=
  certified x (17+y) (34+z) ((which x)[17*y+z]?.getD 0)

theorem denied_of_entry (x y z code : Nat) (ok : certified x y z code = true)
    (known : ∀ p ∈ patterns, Denied p p) : Denied [x,y,z] [x,y,z] := by
  intro m sparse pts
  unfold certified at ok
  split at ok
  · have hx := pts x (by simp)
    have hy := pts y (by simp)
    have hz := pts z (by simp)
    rw [not_middle m hx.2 hy.2 hz.2 hz.1] at ok
    contradiction
  · split at ok
    · exact known _ (List.contains_iff_mem.mp ok) m sparse pts
    · let a := (code-39)%51
      let d := (code-39)/51+1
      change (decide (a+16*d < 51) && (row a d).all (fun j => !([x,y,z].contains j))) = true at ok
      rw [Bool.and_eq_true] at ok
      rcases ok with ⟨lim,miss⟩
      rw [decide_eq_true_eq] at lim
      obtain ⟨t,tt,r⟩ := m.hit a d (by dsimp [d];omega) (by omega)
      have mt := Nat.mul_le_mul_right d (show t ≤ 16 by omega)
      have w := sparse (a+t*d) (by omega) r
      have jrow : a+t*d ∈ row a d := List.mem_map.mpr ⟨t,List.mem_range.mpr tt,rfl⟩
      have bad := List.all_eq_true.mp miss _ jrow
      rw [List.contains_iff_mem.mpr w] at bad
      contradiction

end Green17Lower102
''']
Path('LowerClass.lean').write_text('\n'.join(base))
for x in range(17):
    out=['import LowerClass','','namespace Green17Lower102','set_option maxRecDepth 10000','set_option maxHeartbeats 0','']
    for y in range(17):
        out+=[f'private theorem y{x}_{y} : (List.range 17).all (entry {x} {y}) = true := by decide +kernel']
    out+=['',f'theorem class{x} (y z : Nat) (hy : y < 17) (hz : z < 17) : entry {x} y z = true := by',
          '  have s : (List.range 17).all (entry '+str(x)+' y) = true := by','    match y with']
    out += [f'    | {y} => exact y{x}_{y}' for y in range(17)]
    out+=['    | n+17 => omega','  exact List.all_eq_true.mp s z (List.mem_range.mpr hz)','','end Green17Lower102','']
    Path(f'ClassPart{x:02}.lean').write_text('\n'.join(out))
imports=[f'import HalfCase{i:02}' for i in range(38)]+[f'import ClassPart{i:02}' for i in range(17)]
end=imports+['','namespace Green17Lower102','private theorem known : ∀ p ∈ patterns, Denied p p := by','  intro p hp','  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp',
'  rcases hp with '+' | '.join(['eq']*38)]
for i in range(38):end+=[f'  · exact eq ▸ HalfCase{i:02}.contradiction']
end+=['','private theorem classified (x y z : Nat) (hx : x<17) (hy : y<17) (hz : z<17) :',
      '    entry x y z = true := by', '  match x with']
end +=[f'  | {x} => exact class{x} y z hy hz' for x in range(17)]
end+=['  | n+17 => omega','','theorem no_sparse (x y z : Nat) (hx : x<17) (hy : y<17) (hz : z<17) :',
      '    Denied [x,17+y,34+z] [x,17+y,34+z] :=',
      '  denied_of_entry x (17+y) (34+z) ((which x)[17*y+z]?.getD 0) (classified x y z hx hy hz) known',
      '','#print axioms no_sparse','end Green17Lower102','']
Path('NoSparse.lean').write_text('\n'.join(end))

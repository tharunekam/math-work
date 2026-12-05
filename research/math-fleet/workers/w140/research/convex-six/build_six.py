"""Write out the sixteen choices of upper and lower chain for six ordered labels."""
from itertools import combinations
from pathlib import Path

points = "abcdef"
root = Path(__file__).resolve().parent
p = root / "W140ConvexSix.lean"
out = []
def emit(line=""):out.append(line)
def ls(vertices):return "["+",".join(vertices)+"]"
def sublist(selected):
    term = ".slnil"
    for label in reversed(points):
        term = (".cons_cons" if label in selected else ".cons")+f" {label} ({term})"
    return f"(show {ls(selected)}.Sublist {ls(points)} from {term})"

emit('''import W140ConvexMiddle

/-! A strictly convex six-set forces a forbidden chain or a pair of joined chains. -/

namespace W140Convex
open W126Planar

private theorem filterIn {a f : Vertex} {mid : List Vertex}
    (sub : mid.Sublist (List.finRange 15))
    (bounds : ∀ x ∈ mid, (a < x && x < f) = true) :
    mid.Sublist ((List.finRange 15).filter (fun x => a < x && x < f)) := by
  have h := List.Sublist.filter (fun x => a < x && x < f) sub
  have same := List.filter_eq_self.mpr bounds
  rw [same] at h
  exact h

private theorem reachesOf {p : Points} {a f : Vertex} {mid : List Vertex} {color : Bool}
    (sub : mid.Sublist (List.finRange 15))
    (bounds : ∀ x ∈ mid, (a < x && x < f) = true)
    (signs : chain (positive p) color (a :: mid ++ [f]) = true) :
    reaches p color mid.length a f = true :=
  List.any_eq_true.mpr ⟨mid, mem_choose_length (filterIn sub bounds), signs⟩

private theorem inheritedOrder {xs ys : List Vertex}
    (sub : xs.Sublist ys) (order : ys.Pairwise (fun x y => x < y)) :
    xs.Pairwise (fun x y => x < y) := by
  induction sub with
  | slnil => exact .nil
  | cons a h ih => exact ih (List.pairwise_cons.mp order).2
  | cons_cons a h ih =>
    have rest := List.pairwise_cons.mp order
    exact List.pairwise_cons.mpr ⟨fun b hb => rest.1 b (h.subset hb), ih rest.2⟩

private theorem sixInterior {p : Points} (r : Realizes p) (a b c d e f : Vertex)
    (sub : [a,b,c,d,e,f].Sublist (List.finRange 15)) :
    W126Triangle.HasInterior p [a,b,c,d,e,f] := by
  classical
  apply Classical.byContradiction
  intro noInside
  have sorted := inheritedOrder sub (by decide +kernel)
'''.rstrip())
for i,c in enumerate(points[:-1]):
    prev='sorted' if i==0 else 'tail'+points[i-1]
    emit(f"  have order{c} := List.pairwise_cons.mp {prev}")
    if i<4:emit(f"  have tail{c} := order{c}.2")
    for v in (points[1:5] if i==0 else "f"):
        emit(f"  have lt{c}{v} : {c} < {v} := order{c}.1 {v} (by simp)")
for cs in combinations(points,4):
    key=''.join(cs)
    emit(f"  have q{key} := fourMiddle r sub noInside {sublist(key)}")
for i,j,k in combinations(points,3):
    if i=='a' and k=='f':continue
    rgt=f'q{i}{j}{k}f.1' if k!='f' else ''
    left=f'qa{i}{j}f.2.symm' if i!='a' else ''
    term=f'({rgt}).trans ({left})' if left and rgt else rgt+left
    emit(f"  have m{i}{j}{k} : positive p {i} {j} {k} = positive p a {j} f := {term}")
def chainproof(vertices,indent):
    keys=[f'm{i}{j}{k}' for i,j,k in zip(vertices,vertices[1:],vertices[2:]) if (i,k)!=('a','f')]
    keys.extend('h'+c for c in vertices[1:-1])
    emit(indent+"simp [chain, "+", ".join(keys)+"]")
def side(inside,bit,indent):
    lab='yes' if bit else 'no'
    val='true' if bit else 'false'
    emit(f"{indent}have {lab} : reaches p {val} {len(inside)} a f = true := by")
    emit(f"{indent}  apply reachesOf (mid := {ls(inside)}) ({sublist(inside)}.trans sub)")
    emit(f"{indent}  · intro x hx")
    emit(f"{indent}    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx")
    emit(f"{indent}    rcases hx with "+' | '.join('rfl' for _ in inside))
    for c in inside:
        emit(f'{indent}    '+('· ' if len(inside)>1 else '')+f'simp [lta{c}, lt{c}f]')
    emit(f'{indent}  · change chain (positive p) {val} {ls("a"+inside+"f")} = true')
    chainproof("a"+inside+"f",indent+"    ")
    return lab
def cases(chosen,indent):
    if len(chosen)<4:
        letter=points[len(chosen)+1]
        emit(f"{indent}cases h{letter} : positive p a {letter} f with")
        for bit,val in [(False,'false'),(True,'true')]:
            emit(f"{indent}| {val} =>")
            cases(chosen+[bit],indent+'  ')
        return
    highs=''.join(v for v,b in zip(points[1:-1],chosen) if b)
    lows=''.join(v for v,b in zip(points[1:-1],chosen) if not b)
    if len(highs)>=3 or not highs:
        positive=bool(highs); v='a'+(highs[:3] if positive else lows)+'f'
        field='noPositiveFive' if positive else 'noNegativeSix'
        emit(f"{indent}have forbid := r.{field} {ls(v)} ({sublist(v)}.trans sub) rfl")
        emit(f"{indent}have yes : chain (positive p) {str(positive).lower()} {ls(v)} = true := by")
        chainproof(v,indent+'  ')
        emit(f"{indent}exact Bool.false_ne_true (forbid.symm.trans yes)")
    else:
        side(lows,False,indent);side(highs,True,indent)
        which='inr' if len(highs)==1 else 'inl'
        emit(f"{indent}exact r.noJoined a f ({sublist('af')}.trans sub) (Or.{which} ⟨no, yes⟩)")
cases([],'  ')
emit('')
emit('theorem noConvexSix_of_realizes {p : Points} (r : Realizes p) : NoConvexSix p := by')
emit('  intro xs sub length')
for i,a in enumerate(points):
    pre='  '+'  '*i
    emit(f"{pre}cases xs with")
    emit(f"{pre}| nil => simp at length")
    emit(f"{pre}| cons {a} xs =>")
pre='  '+'  '*6
emit(f"{pre}cases xs with")
emit(f"{pre}| nil => exact sixInterior r a b c d e f sub")
emit(f"{pre}| cons x xs => simp at length")
emit('')
emit('#print axioms noConvexSix_of_realizes')
emit('end W140Convex')
p.write_text('\n'.join(out)+'\n')

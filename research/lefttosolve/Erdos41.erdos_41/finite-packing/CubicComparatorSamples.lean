module
prelude
public import CubicComparatorRoots
public import ComparatorRankBoxes
public import CubicWindowPacking

@[expose] public section
namespace Erdos41.CubicComparatorSamples
open CubicWindowPacking

def make (s x y z : Nat) : Row :=
  let i := s+x
  let j := 2*s+y
  ⟨i,j,CubicComparatorRoots.ceiling (i^3+j^3) (4*s)+z⟩

noncomputable def layer (s width : Nat) : List Row :=
  ComparatorRankBoxes.box s s (width/(75*(s*s))) (make s)

theorem distinct (s width : Nat) : (layer s width).Nodup := by
  apply ComparatorRankBoxes.nodup
  intro i j k u v w eq
  have ex := congrArg Row.x eq
  have ey := congrArg Row.y eq
  change s+i=s+u at ex
  change 2*s+j=2*s+v at ey
  have xu : i=u := by omega
  have yv : j=v := by omega
  subst u
  subst v
  have ez := congrArg Row.z eq
  change _+k=_+w at ez
  exact ⟨rfl,rfl,Nat.add_left_cancel ez⟩

theorem first {s width : Nat} {r : Row} (h : r∈layer s width) :
    s≤r.x ∧ r.x<2*s := by
  obtain ⟨i,hi,j,_,k,_,rfl⟩ := ComparatorRankBoxes.inside h
  change s≤s+i ∧ s+i<2*s
  omega

theorem shape {s width : Nat} {r : Row} (sp : 0<s) (cap : width≤s^3)
    (hr : r∈layer s width) :
    r.x<r.y ∧ r.y<r.z ∧ r.z≤5*s ∧
    r.x^3+r.y^3≤r.z^3 ∧ r.z^3≤r.x^3+r.y^3+width := by
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := ComparatorRankBoxes.inside hr
  exact CubicComparatorRoots.octave s (s+x) (2*s+y) width z sp
    (by omega) (by omega) (by omega) (by omega) cap hz

theorem mass (s width : Nat) (sp : 0<s) (large : 150*(s*s)≤width) :
    width≤150*(layer s width).length := by
  have l := ComparatorRankBoxes.length s s (width/(75*(s*s))) (make s)
  change (layer s width).length=_ at l
  rw [l]
  simpa only [Nat.mul_assoc] using CubicComparatorRoots.octave_mass s width sp large

noncomputable def rows (scales : List Nat) (width : Nat) : List Row :=
  scales.flatMap fun s => layer s width

theorem all_distinct (scales : List Nat) (width : Nat) (nd : scales.Nodup)
    (away : ∀s∈scales,∀t∈scales,s≠t → 2*s≤t ∨ 2*t≤s) :
    (rows scales width).Nodup := by
  apply ComparatorRankBoxes.union_nodup _ _ nd (fun s _ => distinct s width)
  intro s hs t ht ne x hx y hy eq
  have a := first hx
  have b := first hy
  have q := away s hs t ht ne
  subst y
  omega

theorem all_mass (scales : List Nat) (width : Nat)
    (sized : ∀s∈scales,0<s ∧ 150*(s*s)≤width) :
    scales.length*width≤150*(rows scales width).length := by
  induction scales with
  | nil => simp [rows]
  | cons s ss ih =>
    have size := sized s (by simp)
    have head := mass s width size.1 size.2
    have tail := ih fun t ht => sized t (by simp [ht])
    change _ ≤ 150*(layer s width++rows ss width).length
    simp only [List.length_cons,List.length_append,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

end Erdos41.CubicComparatorSamples
#print axioms Erdos41.CubicComparatorSamples.shape
#print axioms Erdos41.CubicComparatorSamples.all_distinct
#print axioms Erdos41.CubicComparatorSamples.all_mass


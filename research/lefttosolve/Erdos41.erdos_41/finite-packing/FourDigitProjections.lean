module
prelude
public import Init

@[expose] public section
namespace Erdos41.FourDigitProjections

abbrev Point := Nat × Nat

inductive Direction
  | first | diagonal | steep | last
  deriving DecidableEq

def project : Direction → Point → Nat
  | .first, (x,_) => x
  | .diagonal, (x,y) => x+y
  | .steep, (x,y) => x+2*y
  | .last, (x,y) => 3*x+2*y

private theorem distinguish (i j : Direction) (ne : i≠j) (p q : Point)
    (h : project i p=project i q) (g : project j p=project j q) : p=q := by
  obtain ⟨x,y⟩:=p
  obtain ⟨u,v⟩:=q
  cases i <;> cases j <;> simp_all [project,Prod.mk.injEq] <;> omega

open Direction

private theorem duplicate (f : Direction → Nat) (hf : ∀ i, f i<3) :
    ∃ i j, i≠j ∧ f i=f j := by
  have h : f first=f diagonal ∨ f first=f steep ∨ f first=f last ∨
      f diagonal=f steep ∨ f diagonal=f last ∨ f steep=f last := by
    have h0:=hf first
    have h1:=hf diagonal
    have h2:=hf steep
    have h3:=hf last
    omega
  rcases h with h|h|h|h|h|h
  · exact ⟨.first,.diagonal,by decide,h⟩
  · exact ⟨.first,.steep,by decide,h⟩
  · exact ⟨.first,.last,by decide,h⟩
  · exact ⟨.diagonal,.steep,by decide,h⟩
  · exact ⟨.diagonal,.last,by decide,h⟩
  · exact ⟨.steep,.last,by decide,h⟩

private theorem recover_member (p : Point) (ys : List Point) (short : ys.length≤3)
    (hit : ∀ d, project d p∈ys.map (project d)) : p∈ys := by
  classical
  have chooseIndex (d : Direction) :
      ∃ j : Fin ys.length, project d p=project d (ys.get j) := by
    obtain ⟨y,hy,eq⟩:=List.mem_map.mp (hit d)
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hy
    exact ⟨j,eq.symm.trans (congrArg (project d) hj.symm)⟩
  let index:=fun d => Classical.choose (chooseIndex d)
  have eq (d) : project d p=project d (ys.get (index d)) :=
    Classical.choose_spec (chooseIndex d)
  obtain ⟨i,j,hij,same⟩:=duplicate (fun d => (index d).val)
    (fun d => Nat.lt_of_lt_of_le (index d).isLt short)
  have ij : index i=index j := Fin.ext same
  have ej:=eq j
  rw [←ij] at ej
  exact List.mem_iff_get.mpr ⟨index i,(distinguish i j hij p _ (eq i) ej).symm⟩

/-- Four one-dimensional projection multisets recover a multiset of up to
three lattice points, including repetitions. -/
theorem recover (xs ys : List Point) (short : xs.length≤3)
    (views : ∀ d, (xs.map (project d)).Perm (ys.map (project d))) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have n := (views .first).length_eq
    have e : ys.length=0 := by simpa using n.symm
    have empty : ys=[] := List.length_eq_zero_iff.mp e
    subst ys
    exact .nil
  | cons p tail ih =>
    have len : ys.length=(p::tail).length := by simpa using (views .first).length_eq.symm
    have mem:=recover_member p ys (by rw [len]; exact short) (fun d => (views d).subset (by simp))
    have move:=List.perm_cons_erase mem
    have rest (d) : (tail.map (project d)).Perm ((ys.erase p).map (project d)) := by
      exact ((views d).trans (move.map (project d))).cons_inv
    have n : tail.length≤3 := by simp only [List.length_cons] at short; omega
    exact ((ih (ys.erase p) n rest).cons p).trans move.symm

end Erdos41.FourDigitProjections
#print axioms Erdos41.FourDigitProjections.recover

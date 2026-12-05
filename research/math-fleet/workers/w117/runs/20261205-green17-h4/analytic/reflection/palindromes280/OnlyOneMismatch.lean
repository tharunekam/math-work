import CanonicalMirror280
namespace Green17Mirror280
open Green17Dyadic

def containsSite (a d x : Nat) : Bool :=
  (List.range 17).any fun j => a+j*d == x

def canShare (h : Nat) : Bool :=
  (List.range 17).any fun k => (List.range (278-16*(k+1))).any fun a =>
    containsSite a (k+1) h && containsSite a (k+1) (277-h)

def eligible : List Nat := [26,41,54,56,67,71,78,80,86,89,93,98,100,101,106,107,111,114,116,119,121,122,125,126,128,131,132,133,134,135,136,137,138]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem share_table : (List.range 139).filter canShare=eligible := by decide +kernel

private theorem on_site (a d x : Nat) (h : ∃ j : Fin 17, a+j.val*d=x) : containsSite a d x=true := by
  obtain ⟨j,hj⟩ := h
  exact List.any_eq_true.mpr ⟨j.val,List.mem_range.mpr j.isLt,by simpa only [beq_iff_eq] using hj⟩

private theorem can_share (a d h : Nat) (hd : 0<d) (fit : a+16*d<278)
    (lhs : ∃i : Fin 17, a+i.val*d=h) (rhs : ∃j : Fin 17, a+j.val*d=277-h) :
    canShare h=true := by
  apply List.any_eq_true.mpr
  refine ⟨d-1,List.mem_range.mpr (by omega),?_⟩
  rw [show d-1+1=d by omega]
  apply List.any_eq_true.mpr
  exact ⟨a,List.mem_range.mpr (by omega),Bool.and_eq_true_iff.mpr ⟨on_site _ _ _ lhs,on_site _ _ _ rhs⟩⟩

theorem unique_mismatch_candidates (hu : reflected.Unsat) (r : Fin 278 → Bool)
    (hr : RedFree r) (hb : BlueFree r) (bad : ¬Conclusion r) (h : Fin 139)
    (sole : ∀ n, n<278 → bit r n ≠ bit r (277-n) → n=h.val ∨ n=277-h.val) :
    h.val∈eligible := by
  obtain ⟨a,d,hd,fit,_,i,j,_,left,li,ri,right⟩ := oriented_gap hu r hr hb bad
  let x := a+i.val*d
  let y := a+j.val*d
  have ile : i.val*d≤16*d := Nat.mul_le_mul_right d (by have := i.isLt;omega)
  have jle : j.val*d≤16*d := Nat.mul_le_mul_right d (by have := j.isLt;omega)
  have xs : x=h.val ∨ x=277-h.val := sole x (by dsimp [x];omega) (by dsimp [x];simp [left,li])
  have ys : y=h.val ∨ y=277-h.val := sole y (by dsimp [y];omega) (by dsimp [y];simp [ri,right])
  have bitsX : bit r x=true := left
  have bitsY : bit r y=false := ri
  have ne : x≠y := by intro eq; rw [eq,bitsY] at bitsX;contradiction
  have both : canShare h.val=true := by
    rcases xs with x₀ | x₁ <;> rcases ys with y₀ | y₁
    · exact False.elim (ne (x₀.trans y₀.symm))
    · exact can_share a d h.val hd fit ⟨i,x₀⟩ ⟨j,y₁⟩
    · exact can_share a d h.val hd fit ⟨j,y₀⟩ ⟨i,x₁⟩
    · exact False.elim (ne (x₁.trans y₁.symm))
  rw [← share_table]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr h.isLt,both⟩

#print axioms share_table
#print axioms unique_mismatch_candidates
end Green17Mirror280

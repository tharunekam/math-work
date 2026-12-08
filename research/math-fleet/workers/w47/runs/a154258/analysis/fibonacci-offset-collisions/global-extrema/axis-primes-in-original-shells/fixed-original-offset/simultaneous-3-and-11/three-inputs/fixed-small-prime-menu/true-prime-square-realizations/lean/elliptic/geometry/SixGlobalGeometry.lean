import SixGeometryRanges

namespace A154258.SixGeometry

def Offset (h : ℕ) : Prop := h=3 ∨ h=11 ∨ h=27
def code (h : ℕ) : ℕ := if h=3 then 1 else if h=11 then 2 else 3

def Original (h p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧
    p+Nat.fib i+(Nat.fib j)^2=center+h

theorem assigned {h p : ℕ} (off : Offset h) (rep : Original h p) : owner p=code h := by
  obtain ⟨prime,odd,i,j,hi,hj,_,eq⟩ := rep
  have hh : h≤27 := by rcases off with e|e|e <;> omega
  have up : center+h≤high := by unfold high; omega
  have ib : i < 366 := by
    by_contra! bad
    have large := large_fib
    have co : Nat.fib 366≤Nat.fib i := Nat.fib_mono bad
    omega
  have jb : j < 184 := by
    by_contra! bad
    have large := large_square
    have co := Nat.pow_le_pow_left (Nat.fib_mono bad) 2
    omega
  have r : RowOK h (code h) i j := by
    have all := all_rows ib jb
    rcases off with rfl|rfl|rfl
    · exact all.1
    · exact all.2.1
    · exact all.2.2
  have ep : center+h-(fibValue i+(fibValue j)^2)=p := by
    rw [fib_value (by omega : i < 368),fib_value (by omega : j < 368)]
    omega
  dsimp only [RowOK] at r
  rw [ep] at r
  have po := Nat.odd_iff.mp odd
  have p2 := prime.two_le
  rcases r hi hj ib (by omega) po with good|same|⟨small,lt⟩|neg
  · exact good
  · exact False.elim (ShortProfile.square_composite (r:=root) (by decide +kernel) (same ▸ prime))
  · rcases prime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p smallDivisors) with one|self <;> omega
  · exact False.elim (ShortProfile.negative_composite neg prime)

private theorem sq_gap {x y : ℕ} (xy : x≤y) : y-x≤y^2-x^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le xy
  cases t with
  | zero => simp
  | succ t =>
    have prod : (x+(t+1))^2=x^2+(t+1)+(2*x*(t+1)+t*(t+1)) := by ring
    omega

private theorem above_range {d : ℕ} (big : high < d) : AxisValue d := by
  unfold AxisValue
  have h : center≤high := by unfold high; omega
  constructor <;> intros <;> omega

/-- Every original Fibonacci difference, ordinary or squared, is rejected by the classifier
when placed on either side of the exact center. The two indices have no upper bound. -/
theorem axis_for_all {i j : ℕ} (hi : 1 < i) (ij : i < j) :
    AxisValue (Nat.fib j-Nat.fib i) ∧ AxisValue ((Nat.fib j)^2-(Nat.fib i)^2) := by
  by_cases jb : j < 368
  · have ib : i < 368 := by omega
    have v := all_axes ib jb hi ij
    simpa only [fib_value ib,fib_value jb] using v
  · let k := j-2
    have jk : j=k+2 := by dsimp [k]; omega
    have ki : i≤k+1 := by omega
    have lk : 366≤k := by omega
    have lower := Nat.fib_mono lk
    have small := Nat.fib_mono ki
    have f : Nat.fib j=Nat.fib k+Nat.fib (k+1) := by rw [jk,Nat.fib_add_two]
    have large := large_fib
    have gap : high < Nat.fib j-Nat.fib i := by omega
    have square := sq_gap (Nat.fib_mono (Nat.le_of_lt ij))
    exact ⟨above_range gap,above_range (by omega)⟩

def OnAxis (p : ℕ) : Prop := p=center ∨ ∃ i j : ℕ, 1 < i ∧ i < j ∧
  (p=center+(Nat.fib j-Nat.fib i) ∨ p+(Nat.fib j-Nat.fib i)=center ∨
   p=center+((Nat.fib j)^2-(Nat.fib i)^2) ∨ p+((Nat.fib j)^2-(Nat.fib i)^2)=center)

private theorem axis_unassigned {p d : ℕ} (v : AxisValue d) (lo : 3≤p) (hi : p≤high)
    (odd : p%2=1) (side : p=center+d ∨ p+d=center) : owner p=0 := by
  rcases side with rfl|eq
  · exact v.1 lo hi odd
  · have sub : center-d=p := by omega
    have a := v.2 (show d≤center by omega) (by omega) (by rwa [sub])
    rwa [sub] at a

theorem avoids_axis {h p : ℕ} (off : Offset h) (rep : Original h p) : ¬OnAxis p := by
  have marked := assigned off rep
  have codepos : code h≠0 := by rcases off with rfl|rfl|rfl <;> decide
  obtain ⟨prime,odd,i,j,_,_,_,eq⟩ := rep
  have hi : p≤high := by
    unfold high
    rcases off with rfl|rfl|rfl <;> omega
  have parity := Nat.odd_iff.mp odd
  have p2 := prime.two_le
  have lo : 3≤p := by omega
  rintro (same|⟨s,t,hs,st,axes⟩)
  · exact ShortProfile.square_composite (r:=root) (by decide +kernel) (same ▸ prime)
  · have cut := axis_for_all hs st
    have zero : owner p=0 := by
      rcases axes with a|a|a|a
      · exact axis_unassigned cut.1 lo hi parity (.inl a)
      · exact axis_unassigned cut.1 lo hi parity (.inr a)
      · exact axis_unassigned cut.2 lo hi parity (.inl a)
      · exact axis_unassigned cut.2 lo hi parity (.inr a)
    exact codepos (marked.symm.trans zero)

/-- The full odd-prime sets at the three original inputs are pairwise disjoint. -/
theorem disjoint {h k p : ℕ} (first : Offset h) (second : Offset k) (different : h≠k)
    (a : Original h p) : ¬Original k p := by
  intro b
  have e := (assigned first a).symm.trans (assigned second b)
  rcases first with rfl|rfl|rfl <;> rcases second with rfl|rfl|rfl <;>
    simp [code] at e different

#print axioms assigned
#print axioms axis_for_all
#print axioms avoids_axis
#print axioms disjoint
end A154258.SixGeometry

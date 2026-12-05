module
prelude
public import ThreeHalvesZero
public import ThreeHalvesFinitePacked

@[expose] public section
namespace Erdos41.PowerSmallWindow
open ThreeHalvesZero

private theorem growth_step (n : Nat) (two : 2≤floorValue n) :
    floorValue n<floorValue (n+1) := by
  have h := floor_bound (3^n) (2^n) (Nat.pow_pos (by decide))
  have e : floorValue (n+1)=(3*3^n)/(2*2^n) := by
    simp [floorValue,Nat.pow_succ,Nat.mul_comm]
  change 2≤3^n/2^n at two
  rw [e]
  change 3^n/2^n<_
  omega

private theorem large_aux (k : Nat) : 2≤floorValue (2+k) := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (growth_step (2+k) ih))

theorem large (n : Nat) (hn : 2≤n) : 2≤floorValue n := by
  simpa only [show 2+(n-2)=n by omega] using large_aux (n-2)

theorem increasing (a b : Nat) (lo : 2≤a) (lt : a<b) : floorValue a<floorValue b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have next := growth_step b (large b (by omega))
    by_cases eq : a=b
    · subst b; exact next
    · exact Nat.lt_trans (ih (by omega)) next

theorem inj (a b : Nat) (oa : 2≤a) (ob : 2≤b) (he : floorValue a=floorValue b) : a=b := by
  by_cases ab : a<b
  · have := increasing a b oa ab; omega
  by_cases ba : b<a
  · have := increasing b a ob ba; omega
  omega

theorem in_row (n : Nat) (lo : 11≤n) (hi : n<38) : floorValue n∈ThreeHalvesFinite.row := by
  rw [ThreeHalvesFinite.row_powers]
  apply List.mem_map.mpr
  refine ⟨n-11,List.mem_range.mpr (by omega),?_⟩
  rw [show n-11+11=n by omega]
  rfl

private theorem shorter (P : Nat → Prop) (B : PrefixTransplant.B3 P) (anchor : Nat) (pa : P anchor)
    (xs ys : List Nat) (px : ∀ a∈xs, P a) (py : ∀ a∈ys, P a)
    (lx : xs.length≤3) (same : xs.length=ys.length) (sums : xs.sum=ys.sum) : xs.Perm ys := by
  let fill := List.replicate (3-xs.length) anchor
  have filler (z : Nat) (hz : z∈fill) : P z := (List.eq_of_mem_replicate hz) ▸ pa
  have xlen : (fill++xs).length=3 := by simp [fill]; omega
  have ylen : (fill++ys).length=3 := by simp only [List.length_append,fill,List.length_replicate]; omega
  apply (List.perm_append_left_iff fill).mp
  exact B _ _ (by intro z hz; rcases List.mem_append.mp hz with l|r; exact filler z l; exact px z r)
    (by intro z hz; rcases List.mem_append.mp hz with l|r; exact filler z l; exact py z r)
    xlen ylen (by simp [sums])

/-- The checked 27-value core also excludes every shorter residual
collision after cancelling common indices. -/
theorem excludes (xs ys : List Nat) (ne : xs≠[]) (lx : xs.length≤3) (same : xs.length=ys.length)
    (px : ∀e∈xs, 11≤e ∧ e<38) (py : ∀e∈ys, 11≤e ∧ e<38)
    (dis : ∀ e∈xs, e∉ys) (sum : (xs.map floorValue).sum=(ys.map floorValue).sum) : False := by
  have supported (ts : List Nat) (h : ∀ e∈ts, 11≤e ∧ e<38) :
      ∀ z∈ts.map floorValue, z∈ThreeHalvesFinite.row := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    exact in_row e (h e he).1 (h e he).2
  have perm := shorter _ ThreeHalvesFinite.finite_b3 (floorValue 11) (in_row 11 (by decide) (by decide))
    _ _ (supported xs px) (supported ys py) (by simpa using lx) (by simpa using same) sum
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil xs ne
  have val := perm.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩)
  obtain ⟨b,hb,samev⟩ := List.mem_map.mp val
  have eq := inj b e (by have := (py b hb).1; omega) (by have := (px e he).1; omega) samev
  exact dis e he (eq ▸ hb)

end Erdos41.PowerSmallWindow
#print axioms Erdos41.PowerSmallWindow.excludes
#print axioms Erdos41.PowerSmallWindow.increasing

module
prelude
public import CubicHoles
public import CrossingLocalBudget

@[expose] public section
namespace Erdos41.CubicComparison
open CrossingBoxes CrossingHorizon CrossingWindow CrossingLocalBudget CubicHoles

def start (h i : Nat) := (h+1)*i
def band (h i x : Nat) := (start h i)^3≤x ∧ x<(start h i+h)^3
def G (h : Nat) := 3*((h+1)+h)^2*((h+1)+h)

noncomputable def sample (A : Nat → Prop) (h i : Nat) : Nat := by
  classical
  exact if yes : ∃x,A x ∧ band h i x then Classical.choose yes else (start h i)^3

theorem in_band (A : Nat → Prop) {h : Nat} (pos : 0<h) (i : Nat) : band h i (sample A h i) := by
  by_cases yes : ∃x,A x ∧ band h i x
  · simpa only [sample,dif_pos yes] using (Classical.choose_spec yes).2
  · rw [sample,dif_neg yes]
    exact ⟨Nat.le_refl _,Nat.pow_lt_pow_left (by omega) (by decide)⟩

theorem honest (A : Nat → Prop) {h i : Nat} (yes : ∃x,A x ∧ band h i x) : A (sample A h i) := by
  simpa only [sample,dif_pos yes] using (Classical.choose_spec yes).1

theorem inc (A : Nat → Prop) {h : Nat} (pos : 0<h) : Increasing (sample A h) := by
  intro i j lt
  have many := Nat.mul_le_mul_left (h+1) (show i+1≤j by omega)
  rw [Nat.mul_succ] at many
  have cmp : start h i+h≤start h j := by dsimp only [start]; omega
  exact Nat.lt_of_lt_of_le (in_band A pos i).2
    (Nat.le_trans (Nat.pow_le_pow_left cmp 3) (in_band A pos j).1)

theorem gaps (A : Nat → Prop) {h : Nat} (pos : 0<h) : Gaps (sample A h) (G h) := by
  have r := regular_band_gap (a:=sample A h) (u:=start h) (N:=0) (B:=h+1) (H:=h)
    (fun i => by simp [start]) (fun i => (in_band A pos i).1) (fun i => (in_band A pos i).2)
  simpa only [G,Nat.zero_add] using r

theorem horizon (A : Nat → Prop) {h m : Nat} (pos : 0<h) (mp : 0<m) :
    2*sample A h (3*m)≤sample A h (6*m) := by
  let B := h+1
  have bm := Nat.le_mul_of_pos_right B mp
  have a : start h (3*m)=3*(B*m) := by dsimp [start,B]; ac_rfl
  have b : start h (6*m)=6*(B*m) := by dsimp [start,B]; ac_rfl
  have comp : start h (3*m)+h≤4*(B*m) := by rw [a]; dsimp only [B] at bm ⊢; omega
  have top := Nat.le_trans (Nat.le_of_lt (in_band A pos (3*m)).2) (Nat.pow_le_pow_left comp 3)
  have lower := (in_band A pos (6*m)).1
  rw [b] at lower
  have order : 2*(4*(B*m))^3≤(6*(B*m))^3 := by
    rw [Nat.mul_pow 4 (B*m),Nat.mul_pow 6 (B*m)]
    change 2*(64*(B*m)^3)≤216*(B*m)^3
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 top) (Nat.le_trans order lower)

theorem local_members (A : Nat → Prop) {h m r : Nat} (hp : 0<h) (mp : 0<m) (rm : r≤m)
    {t : Triple} (ht : t∈box m r)
    (sup : ∀i,m≤i → i≤7*m → A (sample A h i)) : allThree A (record (sample A h) m t) := by
  let f := sample A h
  obtain ⟨a,b,s⟩ := t
  obtain ⟨am,bm,sr⟩ := mem_box.mp ht
  have strict : Increasing f := inc A hp
  have hor : 2*f (3*m)≤f (6*m) := horizon A hp mp
  have one := mono strict (i:=m+a) (j:=3*m) (by omega)
  have two := mono strict (i:=2*m+b) (j:=3*m) (by omega)
  let S := f (m+a)+f (2*m+b)
  have limit : S≤f (6*m) := by dsimp only [S]; omega
  have stop := (crossing_spec (f:=f) (t:=S) ⟨_,limit⟩).2 _ limit
  obtain ⟨_,passed,_,_⟩ := crossing_span (D:=6) strict (gaps A hp) hor mp rm am bm sr
  change 2*m+b<crossing f S+s at passed
  refine ⟨sup (m+a) (by omega) (by omega),sup (2*m+b) (by omega) (by omega),?_⟩
  exact sup (crossing f S+s) (by omega) (by omega)

end Erdos41.CubicComparison
#print axioms Erdos41.CubicComparison.gaps
#print axioms Erdos41.CubicComparison.horizon
#print axioms Erdos41.CubicComparison.local_members

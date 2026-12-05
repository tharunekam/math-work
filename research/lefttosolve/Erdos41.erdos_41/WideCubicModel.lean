module
prelude
public import CrossingSharedValues
public import CubicDeletionBox

@[expose] public section
namespace Erdos41.WideCubicModel
open CrossingHorizon CrossingWindow CrossingSharedValues CubicHoles

def start (h i : Nat) := 4*h*i
def band (h i x : Nat) := (start h i)^3≤x ∧ x<(start h i+2*h)^3
def G (h : Nat) := 648*h^3
def spacing (h m : Nat) := 96*h^3*m^2

noncomputable def sample (A : Nat → Prop) (h i : Nat) : Nat := by
  classical
  exact if yes : ∃x,A x ∧ band h i x then Classical.choose yes else (start h i)^3

theorem in_band (A : Nat → Prop) {h : Nat} (hp : 0<h) (i : Nat) : band h i (sample A h i) := by
  by_cases yes : ∃x,A x ∧ band h i x
  · simpa only [sample,dif_pos yes] using (Classical.choose_spec yes).2
  · rw [sample,dif_neg yes]
    exact ⟨Nat.le_refl _,Nat.pow_lt_pow_left (by omega) (by decide)⟩

theorem honest (A : Nat → Prop) {h i : Nat} (yes : ∃x,A x ∧ band h i x) : A (sample A h i) := by
  simpa only [sample,dif_pos yes] using (Classical.choose_spec yes).1

theorem inc (A : Nat → Prop) {h : Nat} (hp : 0<h) : Increasing (sample A h) := by
  intro i j lt
  have many := Nat.mul_le_mul_left (4*h) (show i+1≤j by omega)
  rw [Nat.mul_succ] at many
  have cmp : start h i+2*h≤start h j := by dsimp only [start]; omega
  exact Nat.lt_of_lt_of_le (in_band A hp i).2
    (Nat.le_trans (Nat.pow_le_pow_left cmp 3) (in_band A hp j).1)

theorem gaps (A : Nat → Prop) {h : Nat} (hp : 0<h) : Gaps (sample A h) (G h) := by
  have r := regular_band_gap (a:=sample A h) (u:=start h) (N:=0) (B:=4*h) (H:=2*h)
    (fun i => by simp [start]) (fun i => (in_band A hp i).1) (fun i => (in_band A hp i).2)
  have eq : 3*(0+4*h+2*h)^2*(4*h+2*h)=G h := by dsimp only [G]; grind only
  rwa [eq] at r

theorem horizon (A : Nat → Prop) {h m : Nat} (hp : 0<h) (mp : 0<m) :
    2*sample A h (3*m)≤sample A h (6*m) := by
  let B := 4*h
  have bm := Nat.le_mul_of_pos_right B mp
  have a : start h (3*m)=3*(B*m) := by dsimp [start,B]; ac_rfl
  have b : start h (6*m)=6*(B*m) := by dsimp [start,B]; ac_rfl
  have comp : start h (3*m)+2*h≤4*(B*m) := by rw [a]; dsimp only [B] at bm ⊢; omega
  have top := Nat.le_trans (Nat.le_of_lt (in_band A hp (3*m)).2) (Nat.pow_le_pow_left comp 3)
  have lo := (in_band A hp (6*m)).1
  rw [b] at lo
  have order : 2*(4*(B*m))^3≤(6*(B*m))^3 := by
    rw [Nat.mul_pow 4 (B*m),Nat.mul_pow 6 (B*m)]
    change 2*(64*(B*m)^3)≤216*(B*m)^3
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 top) (Nat.le_trans order lo)

theorem step (A : Nat → Prop) {h m j : Nat} (hp : 0<h) (mj : m≤j) :
    sample A h j+spacing h m≤sample A h (j+1) := by
  let u := start h j+2*h
  have index := Nat.mul_le_mul_left (4*h) mj
  have lower : 4*h*m≤u := by dsimp [u,start]; omega
  have scale := Nat.mul_le_mul_left (6*h) (Nat.pow_le_pow_left lower 2)
  have unit : (6*h)*(4*h*m)^2=spacing h m := by dsimp only [spacing]; grind only
  rw [unit] at scale
  have left : sample A h j<u^3 := (in_band A hp j).2
  have right := (in_band A hp (j+1)).1
  have next : start h (j+1)=u+2*h := by dsimp [start,u]; rw [Nat.mul_succ]; omega
  rw [next] at right
  have expansion : (u+2*h)^3=u^3+(6*h)*u^2+(12*u*h^2+8*h^3) := by grind only
  rw [expansion] at right
  omega

theorem many (A : Nat → Prop) {h m j : Nat} (hp : 0<h) (mj : m≤j) (n : Nat) :
    sample A h j+n*spacing h m≤sample A h (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have one := step A hp (show m≤j+n by omega)
    rw [Nat.add_assoc] at one
    rw [Nat.succ_mul]
    omega

end Erdos41.WideCubicModel
#print axioms Erdos41.WideCubicModel.step
#print axioms Erdos41.WideCubicModel.horizon
#print axioms Erdos41.WideCubicModel.gaps

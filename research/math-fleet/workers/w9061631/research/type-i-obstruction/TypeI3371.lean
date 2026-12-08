import Mathlib.Tactic

/-! The first new Type-I family for the explicit masked 419-digit prime
works on a complete arithmetic progression. Its two complementary factors
satisfy `103494 * 549 = 5 * 3371^2 + 1`. -/

namespace SierpinskiTypeI3371

def OrderedWitness (p : ℕ) : Prop :=
  ∃ X Y Z u a : ℕ, 0<X ∧ X<Y ∧ Y<Z ∧
    5*X*Y*Z=p*(X*Y+X*Z+Y*Z) ∧ p<5*X ∧ 5*X≤3*p ∧
    5*X-p=103494 ∧ u ∣ X ∧ a ∣ X ∧ (5*X-p) ∣ u+p*a

theorem progression_identity (t : ℕ) :
    let p := 16855*t+14491
    let u := t+7
    let h := 549*t+472
    let X := 3371*u
    let Y := h*u
    let Z := 3371*h*p
    5*X*Y*Z = p*(X*Y+X*Z+Y*Z) := by
  dsimp
  ring

theorem progression_ordered (t : ℕ) (ht : 6≤t) :
    OrderedWitness (16855*t+14491) := by
  let p := 16855*t+14491
  let u := t+7
  let h := 549*t+472
  let X := 3371*u
  let Y := h*u
  let Z := 3371*h*p
  have hu : 0<u := by dsimp [u]; omega
  have hh : 3371<h := by dsimp [h]; omega
  have hup : u<3371*p := by dsimp [u,p]; omega
  have hX : 5*X=p+103494 := by dsimp [X,u,p]; ring
  have hdiff : 5*X-p=103494 := by omega
  refine ⟨X,Y,Z,u,3371,?_,?_,?_,progression_identity t,?_,?_,hdiff,?_,?_,?_⟩
  · dsimp [X]; positivity
  · exact Nat.mul_lt_mul_of_pos_right hh hu
  · have hs := Nat.mul_lt_mul_of_pos_left hup (show 0<h by omega)
    simpa only [Y,Z,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hs
  · omega
  · change 5*X ≤ 3*p
    dsimp [p] at hX ⊢
    omega
  · exact ⟨3371,by dsimp [X]; ring⟩
  · exact ⟨u,rfl⟩
  · change (5*X-p) ∣ u+p*3371
    rw [hdiff]
    exact ⟨h,by dsimp [u,p,h]; ring⟩

def sample : ℕ := 16003494142575810814129512090843797445879952495453286500060565574702712839981933005886589984431801258546757112447987985537493895737532304538123264529405219648502018427536639842270186967551047018875637790394745310430546959275432973336060129309656708918212585045171555192138796588869532355448090893515363161561533241535171612641265595024906661402087735969607057023923113959403814517266629427789452129757308043281890000001

/-- The same prime used in the complete Lucas certificate has an ordered
decomposition on the new class. -/
theorem sample_ordered : OrderedWitness sample := by
  let t := sample/16855
  have hs : sample=16855*t+14491 := by decide +kernel
  have ht : 6≤t := by decide +kernel
  exact hs.symm ▸ progression_ordered t ht

end SierpinskiTypeI3371

module
prelude
public import CrossingGapSpikes

@[expose] public section
namespace Erdos41.CubicHoles
open CrossingHorizon CrossingGapSpikes

theorem cube_step (x d : Nat) : (x+d)^3≤x^3+3*(x+d)^2*d := by
  have identity : x^3+3*(x+d)^2*d=(x+d)^3+(3*x*d^2+2*d^3) := by grind only
  rw [identity]
  exact Nat.le_add_right _ _

theorem regular_band_gap {a u : Nat → Nat} {B H N : Nat}
    (line : ∀i,u i=N+B*i) (above : ∀i,(u i)^3≤a i) (below : ∀i,a i<(u i+H)^3) :
    Gaps a (3*(N+B+H)^2*(B+H)) := by
  intro i
  have up := Nat.le_of_lt (below (i+1))
  have low := above i
  have step : u (i+1)+H=u i+(B+H) := by rw [line (i+1),line i,Nat.mul_succ]; omega
  have grow : u i+(B+H)≤(N+B+H)*(i+1) := by
    rw [line i,Nat.mul_succ,Nat.add_mul,Nat.add_mul]
    omega
  have scale0 := Nat.pow_le_pow_left grow 2
  have scale1 := Nat.mul_le_mul_right (B+H) (Nat.mul_le_mul_left 3 scale0)
  rw [Nat.mul_pow] at scale1
  have algebra : 3*((N+B+H)^2*(i+1)^2)*(B+H)=(3*(N+B+H)^2*(B+H))*(i+1)^2 := by ac_rfl
  rw [algebra] at scale1
  have diff := cube_step (u i) (B+H)
  rw [step] at up
  omega

/-- Every B₃ subset of the naturals misses arbitrarily long runs of
consecutive cubic intervals, arbitrarily far along the cube-root axis. -/
theorem empty_run (A : Nat → Prop) (valid : ListTripleBridge.Unique A) (H N : Nat) :
    ∃k,N≤k ∧ ∀x,A x → k^3≤x → (k+H)^3≤x := by
  apply Classical.byContradiction
  intro no
  let B := H+1
  let u := fun i : Nat => N+B*i
  have point (i : Nat) : ∃x,A x ∧ (u i)^3≤x ∧ x<(u i+H)^3 := by
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨u i,Nat.le_add_right _ _,fun x hx above => ?_⟩
    exact Nat.le_of_not_gt (fun below => none ⟨x,hx,above,below⟩)
  let a := fun i : Nat => Classical.choose (point i)
  have spec (i : Nat) : A (a i) ∧ (u i)^3≤a i ∧ a i<(u i+H)^3 := Classical.choose_spec (point i)
  have inc : Increasing a := by
    intro i j lt
    have many := Nat.mul_le_mul_left B (show i+1≤j by omega)
    rw [Nat.mul_succ] at many
    have order : u i+H≤u j := by dsimp only [u]; dsimp only [B] at many ⊢; omega
    exact Nat.lt_of_lt_of_le (spec i).2.2 (Nat.le_trans (Nat.pow_le_pow_left order 3) (spec j).2.1)
  have range (x : Nat) (hx : ∃i,a i=x) : A x := by obtain ⟨i,rfl⟩ := hx; exact (spec i).1
  have unique : ListTripleBridge.Unique (fun x => ∃i,a i=x) := by
    intro l r hl hr
    exact valid l r (fun x hx => range x (hl x hx)) (fun x hx => range x (hr x hx))
  exact no_bound a _ inc unique (regular_band_gap (B:=B) (H:=H) (N:=N)
    (fun _ => rfl) (fun i => (spec i).2.1) (fun i => (spec i).2.2))

end Erdos41.CubicHoles
#print axioms Erdos41.CubicHoles.regular_band_gap
#print axioms Erdos41.CubicHoles.empty_run

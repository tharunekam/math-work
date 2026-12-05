import CollisionGeometry

namespace Rule30Collision
def Law (x : Nat → Int → Bool) := ∀t i, x (t+1) i=step (x t) i
def WhiteBlock (x : Int → Bool) (j : Int) (g : Nat) :=
  ∀i, j≤i → i<j+(g:Int) → x i=false

private theorem first_false (a b : Bool) : false=(a || b) → a=false := by
  cases a <;> cases b <;> decide

/-- A primitive doubling sheet contains at most a half-period of
consecutive white sites. The half-period endpoint is attainable. -/
theorem gap_at_dyadic_drop {u : Int → Bool} {p : Nat} (hp : 2≤p)
    (per : Per u (2*p)) (drop : Per (step u) p) (fresh : u≠shifted u (p:Int))
    (j : Int) : ¬WhiteBlock u j (p+1) := by
  intro off
  have a : WhiteAt u (shifted u (p:Int)) j :=
    ⟨off j (by omega) (by omega),off (j+(p:Int)) (by omega) (by omega)⟩
  have b:=off (j+1) (by omega) (by omega)
  have c:=off (j+2) (by omega) (by omega)
  have e : step u (j+1)=step (shifted u (p:Int)) (j+1) := by
    rw [output_shifted,drop]
  unfold step at e
  rw [show j+1-1=j by omega,show j+1+1=j+2 by omega,a.1,a.2,b,c] at e
  have mid : shifted u (p:Int) (j+1)=false := first_false _ _ (by simpa using e)
  exact ((dyadic_collision (by omega) per drop fresh j).2 a).1 ⟨b,mid⟩

theorem block_cone (x : Nat → Int → Bool) (law : Law x) (j : Int) (g : Nat)
    (off : WhiteBlock (x 0) j g) (k : Nat) (i : Int)
    (lo : j+(k:Int)≤i) (hi : i<j+(g:Int)-(k:Int)) : x k i=false := by
  induction k generalizing i with
  | zero => exact off i (by omega) (by omega)
  | succ k ih =>
    rw [law k i]
    unfold step
    rw [ih (i-1) (by omega) (by omega),ih i (by omega) (by omega),
      ih (i+1) (by omega) (by omega)]

/-- A current white block with a black right endpoint is limited both
by its full spatial period and by any future genuine halving. -/
theorem gap_before_dyadic_drop (x : Nat → Int → Bool) (law : Law x)
    {p : Nat} (hp : 2≤p) (k : Nat) (full : Per (x 0) (2*p))
    (per : Per (x k) (2*p)) (drop : Per (step (x k)) p)
    (fresh : x k≠shifted (x k) (p:Int)) (j : Int) (g : Nat)
    (off : WhiteBlock (x 0) j g) (pin : x 0 (j+(g:Int))=true) :
    g<2*p ∧ g≤2*k+p := by
  constructor
  · by_contra small
    let v:=j+(g:Int)-((2*p:Nat):Int)
    have b:=off v (by dsimp [v]; omega) (by dsimp [v]; omega)
    have e:=full v
    rw [show v+((2*p:Nat):Int)=j+(g:Int) by dsimp [v]; omega,pin,b] at e
    cases e
  · by_contra wide
    apply gap_at_dyadic_drop hp per drop fresh (j+(k:Int))
    intro i lo hi
    exact block_cone x law j g off k i lo (by omega)

/-- An explicit subcritical linear bound on the attaining period at
the latest inverse jump gives a proportional finite-pulse floor.
The parameter K permits an additive constant in the period bound. -/
theorem period_three_slope (t u k p g K : Nat) (depth : k+u=t)
    (size : 2*p≤3*u+K) (width : g<2*p) (drift : g≤2*k+p) :
    7*g≤12*t+4*K ∧ 2*t≤7*(2*t-g)+4*K := by omega

end Rule30Collision
#print axioms Rule30Collision.gap_at_dyadic_drop
#print axioms Rule30Collision.block_cone
#print axioms Rule30Collision.gap_before_dyadic_drop
#print axioms Rule30Collision.period_three_slope

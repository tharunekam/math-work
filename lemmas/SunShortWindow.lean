prelude
import Init.Data.AC
import Init.Data.Int.Pow
import Init.Data.Nat.Sqrt.Lemmas
import Init.Omega

/-! An upper gap bound for translated sums of two squares with both
coordinates in prescribed residue classes. The first coordinate is rounded
below the square root and the second above the square root of the remainder. -/
namespace SunShortWindow

private theorem squares (n : Nat) : n.sqrt^2 ≤ n ∧ n < (n.sqrt+1)^2 := by
  simpa only [Nat.pow_two] using And.intro (Nat.sqrt_le n) (Nat.lt_succ_sqrt n)

private theorem square_add (a b : Nat) :
    (a+b)^2 = a^2 + 2*(a*b) + b^2 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm b a]
  omega

private theorem double_product (a b : Nat) : 2*(a*b) ≤ a^2+b^2 := by
  have le (u v : Nat) (h : u≤v) : 2*(u*v) ≤ u^2+v^2 := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
    rw [e,square_add,Nat.mul_add,Nat.pow_two u]
    omega
  rcases Nat.le_total a b with h | h
  · exact le a b h
  · simpa only [Nat.mul_comm b a,Nat.add_comm (b^2)] using le b a h

private theorem residue (k r G : Nat) : (k*G+r%G)%G = r%G := by
  rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_mod]

private theorem below (s G a : Nat) (pos : 0<G) (room : G≤s) :
    ∃ x, x%G=a%G ∧ x≤s ∧ s<x+G := by
  let r := a%G
  let k := (s-r)/G
  refine ⟨k*G+r,residue k a G,?_⟩
  have hr : r<G := Nat.mod_lt _ pos
  have eq := Nat.mod_add_div (s-r) G
  rw [Nat.mul_comm G] at eq
  have rem := Nat.mod_lt (s-r) pos
  change (s-r)%G+k*G = s-r at eq
  omega

private theorem above (t G b : Nat) (pos : 0<G) :
    ∃ y, y%G=b%G ∧ t<y ∧ y≤t+2*G := by
  let k := t/G
  refine ⟨(k+1)*G+b%G,residue (k+1) b G,?_⟩
  have eq := Nat.mod_add_div t G
  rw [Nat.mul_comm G] at eq
  change t%G+k*G=t at eq
  have rem := Nat.mod_lt t pos
  have rb := Nat.mod_lt b pos
  rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem remainder_bound {N s x G : Nat} (upper : N<(s+1)^2)
    (xs : x≤s) (close : s<x+G) (gs : G≤s) : N-x^2 ≤ 3*(s*G) := by
  have ht := Nat.pow_le_pow_left (show s+1≤x+G from close) 2
  rw [square_add x G] at ht
  have small := Nat.mul_le_mul_right G xs
  have gg := Nat.mul_le_mul_right G gs
  rw [← Nat.pow_two] at gg
  omega

private theorem error_bound {D t y G : Nat} (floor : t^2≤D) (yb : y≤t+2*G) :
    y^2-D ≤ 4*G*(t+G) := by
  have up := Nat.pow_le_pow_left yb 2
  rw [square_add,Nat.mul_pow] at up
  have re : t*(2*G)=2*(G*t) := by ac_rfl
  rw [re] at up
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_two]
  omega

/-- From every sufficiently large threshold, positive displacement into
prescribed coordinate classes has fourth power at most 2^14 G^6 X. -/
theorem short_window (T X G a b : Nat) (hG : 0<G) (ready : T+G^2 ≤ X) :
    ∃ x y : Nat, x%G=a%G ∧ y%G=b%G ∧ X<T+x^2+y^2 ∧
      (T+x^2+y^2-X)^4 ≤ 16384*G^6*X := by
  let N := X-T
  let s := N.sqrt
  have nn : T+N=X := by dsimp [N]; omega
  have hsq := squares N
  change s^2≤N ∧ N<(s+1)^2 at hsq
  have gs : G≤s := by
    apply Nat.le_of_not_gt
    intro bad
    have large := Nat.pow_le_pow_left (show s+1≤G from bad) 2
    omega
  obtain ⟨x,rx,xs,close⟩ := below s G a hG gs
  let D := N-x^2
  let t := D.sqrt
  have small := Nat.le_trans (Nat.pow_le_pow_left xs 2) hsq.1
  have rest : x^2+D=N := by dsimp [D]; omega
  have tsq := squares D
  change t^2≤D ∧ D<(t+1)^2 at tsq
  obtain ⟨y,ry,over,yb⟩ := above t G b hG
  have pass := Nat.pow_le_pow_left (show t+1≤y from over) 2
  have positive : X<T+x^2+y^2 := by omega
  refine ⟨x,y,rx,ry,positive,?_⟩
  let δ := T+x^2+y^2-X
  have ed : δ=y^2-D := by dsimp [δ]; omega
  have step := error_bound tsq.1 yb
  rw [← ed] at step
  have ds : D≤3*(s*G) := remainder_bound hsq.2 xs close gs
  have gg := Nat.mul_le_mul_right G gs
  rw [← Nat.pow_two] at gg
  have prod := double_product t G
  have radius : (t+G)^2≤8*(s*G) := by rw [square_add]; omega
  have sq : δ^2 ≤ 128*(G^3*s) := by
    calc δ^2 ≤ (4*G*(t+G))^2 := Nat.pow_le_pow_left step 2
         _ = 16*G^2*(t+G)^2 := by rw [Nat.mul_pow,Nat.mul_pow]
         _ ≤ 16*G^2*(8*(s*G)) := Nat.mul_le_mul_left _ radius
         _ = 128*(G^3*s) := by
           rw [Nat.pow_succ G 2]
           change _ = (16*8)*(G^2*G*s)
           ac_rfl
  have ss : s^2 ≤ X := by omega
  change δ^4 ≤ _
  calc δ^4 = (δ^2)^2 := by rw [← Nat.pow_mul]
       _ ≤ (128*(G^3*s))^2 := Nat.pow_le_pow_left sq 2
       _ = 16384*G^6*s^2 := by
         rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc]
       _ ≤ 16384*G^6*X := Nat.mul_le_mul_left _ ss

#print axioms short_window
end SunShortWindow

import BoundaryMeaning
import BoundaryParities
import CornerTree

/-! Rule out both same-parity boundary hits from one physical opposite-parity tree. -/
namespace Green17FirstZero.Boundary
open Green17Embed12 Green17Embed12.Catalogue Green17Embed12.TreeCertificate
open Green17Projected.Registry

private theorem population_congr (g h : Nat → Bool) (n : Nat)
    (eqn : ∀i : Nat,i<n → g i=h i) :
    Green17FirstZero.population g n=Green17FirstZero.population h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Green17FirstZero.population,ih (fun i hi=>eqn i (by omega)),eqn n (by omega)]

private theorem shift_count (g : Nat → Bool) (n : Nat) :
    Green17FirstZero.population (fun i=>g (i+1)) n+(if g 0 then 1 else 0)=
    Green17FirstZero.population g (n+1) := by
  induction n with
  | zero => simp [Green17FirstZero.population]
  | succ n ih =>
    simp only [Green17FirstZero.population] at ih ⊢
    omega

private theorem reverse_count (g : Nat → Bool) (n : Nat) :
    Green17FirstZero.population (fun i=>g (n-1-i)) n=Green17FirstZero.population g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same : (fun i : Nat=>g (n+1-1-(i+1)))=(fun i : Nat=>g (n-1-i)) := by
      funext i
      congr 1
      omega
    calc
      _ = Green17FirstZero.population (fun i=>g (n+1-1-(i+1))) n+
        (if g (n+1-1-0) then 1 else 0) := (shift_count (fun i=>g (n+1-1-i)) n).symm
      _ = _ := by rw [same,ih,show n+1-1-0=n by omega] <;> rfl

theorem reflected_half_count (f : Nat → Bool) :
    Green17FirstZero.population (half (reflect f) 0) 139=
    Green17FirstZero.population (half f 1) 139 := by
  calc
    _ = Green17FirstZero.population (fun i=>half f 1 (139-1-i)) 139 := by
      apply population_congr
      intro i fit
      simp only [half,reflect]
      congr 1
      omega
    _ = _ := reverse_count _ _

private theorem no_even_corner (closed : source.Unsat) (f : Nat → Bool) (m : Coloring f)
    (size : Green17FirstZero.population (half f 0) 139=12) :
    ¬(FrontHit f 0 ∧ BackHit f 0) := by
  rintro ⟨⟨i,low,hit⟩,⟨j,head,tail,endHit⟩⟩
  have shape:=corner_shape closed (half f 0) (half_local f m 0 (by decide)) size
    ⟨i,by omega,hit⟩ ⟨j,by omega,by omega,endHit⟩
  exact corner_excluded f m
    (by simpa only [Pinned,Identifies,half,Nat.add_zero,points,cornerPoints] using shape)

theorem opposite_from_sparse (closed : source.Unsat) (f : Nat → Bool) (m : Coloring f)
    (even : Green17FirstZero.population (half f 0) 139=12)
    (odd : Green17FirstZero.population (half f 1) 139=12) :
    (FrontHit f 0 ∧ ¬FrontHit f 1 ∧ ¬BackHit f 0 ∧ BackHit f 1) ∨
    (FrontHit f 1 ∧ ¬FrontHit f 0 ∧ ¬BackHit f 1 ∧ BackHit f 0) := by
  apply opposite_boundary_parities f m (no_even_corner closed f m even)
  rintro ⟨⟨i,low,red⟩,⟨j,rlo,rhi,z⟩⟩
  have count : Green17FirstZero.population (half (reflect f) 0) 139=12 :=
    (reflected_half_count f).trans odd
  apply no_even_corner closed (reflect f) (reflect_model f m) count
  constructor
  · refine ⟨138-j,by omega,?_⟩
    simpa only [half,reflect,show 277-(2*(138-j)+0)=2*j+1 by omega] using z
  · refine ⟨138-i,by omega,by omega,?_⟩
    simpa only [half,reflect,show 277-(2*(138-i)+0)=2*i+1 by omega] using red

#print axioms reflected_half_count
#print axioms opposite_from_sparse
end Green17FirstZero.Boundary

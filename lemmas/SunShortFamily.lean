prelude
import lemmas.SunDyadicFamily
import lemmas.SunShortWindow

/-! Short intervals containing a represented value whose least second restricted
root is exactly 3125. The short-window construction supplies coordinates in the
two prescribed classes. The coordinate-modulus budget absorbs its coefficient. -/
namespace SunShortFamily

open SunBaseNine.CoverBudget SunChannel3125

private theorem short_inputs {G X d : Nat} (hg : max T 16384 ≤ G) (hd : 0<d)
    (cap : G^(7*d) < X) : T+G^2 ≤ X := by
  have hT := Nat.le_trans (Nat.le_max_left ..) hg
  have hG := Nat.le_trans (Nat.le_max_right ..) hg
  have gp : 0<G := by omega
  have hsq : G≤G^2 := by simpa only [Nat.pow_one] using
    (Nat.pow_le_pow_right (n:=G) gp (by decide : 1≤2))
  calc
    T+G^2 ≤ 2*G^2 := by omega
    _ ≤ G*G^2 := Nat.mul_le_mul_right _ (by omega)
    _ = G^3 := Nat.pow_succ'.symm
    _ ≤ G^(7*d) := Nat.pow_le_pow_right gp (by omega)
    _ ≤ X := Nat.le_of_lt cap

private theorem gap_power {G X L d : Nat} (hg : 16384 ≤ G)
    (cap : G^(7*d) < X) (bound : L^4 ≤ 16384*G^6*X) : L^(4*d) ≤ X^(d+1) := by
  have coeff : 16384*G^6 ≤ G^7 := by
    calc
      16384*G^6 ≤ G*G^6 := Nat.mul_le_mul_right _ hg
      _ = G^7 := Nat.pow_succ'.symm
  have lift := Nat.pow_le_pow_left (Nat.le_trans bound (Nat.mul_le_mul_right X coeff)) d
  calc
    L^(4*d) = (L^4)^d := Nat.pow_mul ..
    _ ≤ (G^7*X)^d := lift
    _ = G^(7*d)*X^d := by rw [Nat.mul_pow,← Nat.pow_mul]
    _ ≤ X*X^d := Nat.mul_le_mul_right _ (Nat.le_of_lt cap)
    _ = X^(d+1) := Nat.pow_succ'.symm

/-- For every positive integer d, each sufficiently large X has a represented
n above X with (n-X)^(4d) ≤ X^(d+1), n ≡ 7 mod 8 and least second root 3125. -/
theorem short_gap_minimum_3125 (d : Nat) (hd : 0<d) :
    ∃ X₀ : Nat, ∀ X ≥ X₀, ∃ n : Nat, X<n ∧ n≤2*X ∧ n%8=7 ∧
      IsLeastSecond n 3125 ∧ (n-X)^(4*d) ≤ X^(d+1) := by
  obtain ⟨start,classes⟩ := SunBaseNine.Family.eventual_coordinate_classes
  obtain ⟨B,cut⟩ := SunDyadicFamily.dyadic_cutoff (7*d) start
  refine ⟨B,?_⟩
  intro X large
  obtain ⟨E,ready,hit,_,cap⟩ := cut X large
  obtain ⟨a,b,controls⟩ := classes E ready
  let G := coordinateModulus E
  have gp : 0<G := SunBaseNine.Family.coordinate_modulus_positive E
  have hg : max T 16384 ≤ G := Nat.le_trans (by decide : max T 16384 ≤ M)
    (Nat.le_of_dvd gp (progression_modulus_dvd E))
  obtain ⟨x,y,hx,hy,low,bound⟩ := SunShortWindow.short_window T X G a b gp
    (short_inputs hg hd cap)
  let n := T+x^2+y^2
  have power : (n-X)^(4*d) ≤ X^(d+1) :=
    gap_power (Nat.le_trans (Nat.le_max_right ..) hg) cap bound
  have xp : 0<X := Nat.lt_trans (Nat.pow_pos gp) cap
  have le : n-X ≤ X := (Nat.pow_le_pow_iff_left (by omega : 4*d≠0)).mp
    (Nat.le_trans power (Nat.pow_le_pow_right xp (by omega)))
  have upper : n≤2*X := by omega
  obtain ⟨mod8,least⟩ := controls x y hx hy (Nat.lt_of_le_of_lt upper hit)
  exact ⟨n,low,upper,mod8,least,power⟩

/-- An open interval containing no admissible value has the same eventual
length bound. In particular it applies between any two consecutive values
congruent to seven whose least second restricted root is 3125. -/
theorem consecutive_gap_minimum_3125 (d : Nat) (hd : 0<d) :
    ∃ U₀ : Nat, ∀ u ≥ U₀, ∀ v : Nat,
      (∀ m : Nat, u<m → m<v → ¬ (m%8=7 ∧ IsLeastSecond m 3125)) →
      (v-u)^(4*d) ≤ u^(d+1) := by
  obtain ⟨B,next⟩ := short_gap_minimum_3125 d hd
  refine ⟨B,?_⟩
  intro u hu v empty
  obtain ⟨n,lo,_,mod8,least,bound⟩ := next u hu
  have vn : v≤n := Nat.le_of_not_gt (fun h => empty n lo h ⟨mod8,least⟩)
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right vn u) (4*d)) bound

#print axioms short_gap_minimum_3125
#print axioms consecutive_gap_minimum_3125

end SunShortFamily

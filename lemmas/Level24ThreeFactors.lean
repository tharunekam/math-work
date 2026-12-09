import Level24ActiveComponents

/-! The actual three integer factors for indices 5, 15 and 45. -/
namespace Level24ThreeFactors

private def eval : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, u => c + u * eval cs u

/-- The parameter u is X−1. Shifted coefficients are nonnegative integers. -/
def first (u : Nat) := eval [1,2,4,3,1] u
def second (u : Nat) := eval [1,4,30,76,99,76,35,9,1] u
def shift (u : Nat) := eval [0,3,3,1] u
def third (u : Nat) := second (shift u)

private theorem cubic (u : Nat) : first u * second u = first (shift u) := by
  simp only [first,second,shift,eval]
  grind

private theorem quintic (u : Nat) : (u+1+1)*first u = (u+1)^5+1 := by
  simp only [first,eval]
  grind

private theorem shift_cube (u : Nat) : shift u+1 = (u+1)^3 := by
  simp only [shift,eval]
  grind

theorem product (u : Nat) :
    ((u+1)^9+1) * (first u * second u * third u) = (u+1)^45+1 := by
  rw [third, cubic u, cubic (shift u)]
  have e : shift (shift u)+1 = (u+1)^9 := by
    rw [shift_cube,shift_cube,← Nat.pow_mul]
  calc
    _ = (shift (shift u)+1+1)*first (shift (shift u)) := by rw [e]
    _ = (shift (shift u)+1)^5+1 := quintic _
    _ = (u+1)^45+1 := by rw [e,← Nat.pow_mul]

private theorem eval_mod (cs : List Nat) {u v : Nat} (h : u%19=v%19) :
    eval cs u % 19 = eval cs v % 19 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (c+u*eval cs u)%19=(c+v*eval cs v)%19
    rw [Nat.add_mod c (u*eval cs u),Nat.add_mod c (v*eval cs v),
        Nat.mul_mod u (eval cs u),Nat.mul_mod v (eval cs v),h,ih]

theorem residues {u : Nat} (h : u%19=3) :
    first u%19=15 ∧ second u%19=2 ∧ third u%19=7 := by
  have hu : u%19=3%19 := h
  have hshift : shift u%19=shift 3%19 := eval_mod _ hu
  exact ⟨(eval_mod _ hu).trans (by decide : first 3%19=15),
    (eval_mod _ hu).trans (by decide : second 3%19=2),
    (eval_mod _ hshift).trans (by decide : third 3%19=7)⟩

/-- The three factors divide the same odd primary half with their entire product. -/
theorem divides_primary (u t : Nat) (xodd : (u+1)%2=1) (todd : t%2=1) (divisor : 45 ∣ t) :
    first u * second u * third u ∣ ((u+1)^t+1)/2 := by
  have odd9 : (u+1)^9%2=1 := by rw [Nat.pow_mod (u+1) 9 2,xodd] <;> decide
  have even : 2 ∣ ((u+1)^9+1) := Nat.dvd_of_mod_eq_zero (by omega)
  have seed := Nat.mul_dvd_mul even (Nat.dvd_refl (first u * second u * third u))
  rw [product] at seed
  exact Level24ActiveComponents.lift_to_half seed todd divisor

/-- Factors at indices one, three and nine complete the full factorization. -/
def normalized (u : Nat) : Nat := (u+2)/2
def atThree (u : Nat) : Nat := eval [1,1,1] u
def atNine (u : Nat) : Nat := atThree (shift u)

private theorem cubic_pair (u : Nat) : (u+2)*atThree u = (u+1)^3+1 := by
  simp only [atThree,eval]
  grind

theorem normalized_product (u : Nat) (odd : (u+1)%2=1) :
    2 * (normalized u * atThree u * atNine u) = (u+1)^9+1 := by
  have even : 2 * normalized u = u+2 := by unfold normalized; omega
  have first_pair : 2 * (normalized u * atThree u) = (u+1)^3+1 := by
    rw [← Nat.mul_assoc,even,cubic_pair]
  rw [← Nat.mul_assoc,first_pair,atNine,← shift_cube]
  change (shift u+2)*atThree (shift u)=(u+1)^9+1
  rw [cubic_pair,shift_cube,← Nat.pow_mul]

theorem six_factors (u : Nat) (odd : (u+1)%2=1) :
    2 * ((normalized u * atThree u * atNine u) * (first u * second u * third u)) = (u+1)^45+1 := by
  rw [← Nat.mul_assoc,normalized_product u odd,product]

theorem normalized_residues {u : Nat} (h : u%19=3) (odd : (u+1)%2=1) :
    normalized u % 19 = 12 ∧ atThree u % 19 = 13 ∧ atNine u % 19 = 5 := by
  have e : 2 * normalized u = u+2 := by unfold normalized; omega
  have hm := congrArg (fun a : Nat => a%19) e
  change 2*normalized u%19=(u+2)%19 at hm
  rw [Nat.mul_mod, Nat.add_mod u 2 19,h] at hm
  change (2*(normalized u%19))%19=5 at hm
  have tab : ∀ s : Fin 19, (2*s.val)%19=5 → s.val=12 := by decide
  have hu : u%19=3%19 := h
  have sh : shift u%19=shift 3%19 := eval_mod _ hu
  exact ⟨tab ⟨_,Nat.mod_lt _ (by decide)⟩ hm, (eval_mod _ hu).trans (by decide : atThree 3%19=13),
    (eval_mod _ sh).trans (by decide : atNine 3%19=5)⟩

/-- The six factors divide the primary half jointly whenever 45 divides the odd multiplier. -/
theorem six_divide_primary (u t : Nat) (xodd : (u+1)%2=1) (todd : t%2=1) (h45 : 45 ∣ t) :
    ((normalized u * atThree u * atNine u) * (first u * second u * third u)) ∣ ((u+1)^t+1)/2 :=
  Level24ActiveComponents.lift_to_half ((six_factors u xodd) ▸ Nat.dvd_refl _) todd h45

end Level24ThreeFactors

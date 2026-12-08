import SeedValuationSplit

/-! Dyadic information in the coefficient of a seed and in the product outside a suffix. -/

namespace SeedDyadicCoefficients

/-- A residue of the inverse of `53^b` for both relevant dyadic moduli. -/
def inv (b : Nat) := 217629^b

def rowC (b : Nat) := max 1029 (inv b % 262144)

def complementC (b : Nat) := max 1 (min (inv b % 1048576) (3*inv b % 1048576))

private theorem lift_inverse {M : Nat} (hm : 1 < M) (h : 53*217629 % M = 1) (b : Nat) :
    (53^b*inv b) % M = 1 := by
  induction b with
  | zero => simp [inv, Nat.mod_eq_of_lt hm]
  | succ b ih =>
    change (53^(b+1)*217629^(b+1)) % M = 1
    have eq : 53^(b+1)*217629^(b+1) = (53^b*inv b)*(53*217629) := by
      simp only [Nat.pow_succ, inv]
      ac_rfl
    rw [eq, Nat.mul_mod, ih, h]
    simp [Nat.mod_eq_of_lt hm]

private theorem cancel_residue {x y j M a : Nat} (inv_ok : (y*j)%M=1)
    (res : (x*y)%M = a) : x%M = (a*j)%M := by
  calc
    x%M = (x*((y*j)%M))%M := by rw [inv_ok, Nat.mul_one]
    _ = (x*(y*j))%M := Nat.mul_mod_mod x (y*j) M
    _ = ((x*y)*j)%M := by rw [Nat.mul_assoc]
    _ = (((x*y)%M)*j)%M := (Nat.mod_mul_mod _ _ _).symm
    _ = _ := by rw [res]

/-- In the progression `q = 1 mod 2^19`, the ordinary cofactor is at least
the least residue of the inverse of `53^b` modulo `2^18`. -/
theorem row_bound {q c b : Nat} (big : 1029 ≤ c) (residue : q%524288 = 1)
    (form : q+1 = 2*c*53^b) :
    rowC b ≤ c ∧ (2*rowC b-1)*53^b ≤ q := by
  rw [Nat.mul_assoc] at form
  have h : (c*53^b)%262144 = 1 := by omega
  have residue_c := cancel_residue (lift_inverse (M := 262144) (by decide) (by decide) b) h
  rw [Nat.one_mul] at residue_c
  have cb : rowC b ≤ c := by
    unfold rowC
    apply Nat.max_le.mpr
    exact ⟨big, residue_c ▸ Nat.mod_le c _⟩
  refine ⟨cb, ?_⟩
  have positive : 0 < 53^b := Nat.pow_pos (by decide)
  have bound := Nat.mul_le_mul_right (53^b) (Nat.mul_le_mul_left 2 cb)
  have rpos : 0 < rowC b := Nat.lt_of_lt_of_le (by decide : 0 < 1029) (Nat.le_max_left ..)
  rw [Nat.sub_mul]
  rw [← Nat.mul_assoc] at form
  simp only [Nat.one_mul]
  omega

private theorem complement_sign {rows : List (Nat × Nat)} {A b m : Nat}
    (less : b ≤ m) (form : 53^m+1 = 2*A*(rows.map Prod.fst).prod)
    (res : ∀ v ∈ rows, 53^b ∣ v.1+1) :
    (53^b : Nat) ∣ (2*A-1) ∨ (53^b : Nat) ∣ (2*A+1) := by
  let d := 53^b
  let X := 2*A
  let B := (rows.map Prod.fst).prod
  have large : 1 < X := by
    dsimp [X]
    cases A with
    | zero => simp at form
    | succ => omega
  have eqn : (53^m : Nat)+1 = X*B := form
  have ieqn : ((53^m : Nat) : Int)+1 = (X : Int)*(B : Int) := congrArg Int.ofNat eqn
  have whole : (d : Int) ∣ (X : Int)*(B : Int)-1 := by
    have dvd : (d : Int) ∣ ((53^m : Nat) : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 53 less)
    rwa [← ieqn, Int.add_sub_cancel]
  obtain ⟨k, hk⟩ := whole
  have sign := SeedValuationSplit.product_sign d (rows.map Prod.fst) (by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact res v hv)
  change (d : Int) ∣ (B : Int)-1 ∨ (d : Int) ∣ (B : Int)+1 at sign
  change d ∣ X-1 ∨ d ∣ X+1
  rcases sign with ⟨j,hj⟩ | ⟨j,hj⟩
  · left
    apply Int.ofNat_dvd.mp
    have hx : ((X-1 : Nat) : Int) = (X : Int)-1 := by omega
    rw [hx]
    refine ⟨k-X*j, ?_⟩
    calc
      (X : Int)-1 = ((X : Int)*B-1)-X*((B : Int)-1) := by grind
      _ = d*(k-X*j) := by rw [hk,hj]; grind
  · right
    apply Int.ofNat_dvd.mp
    change (d : Int) ∣ (X : Int)+1
    refine ⟨X*j-k, ?_⟩
    calc
      (X : Int)+1 = X*((B : Int)+1)-((X : Int)*B-1) := by grind
      _ = d*(X*j-k) := by rw [hk,hj]; grind

/-- The dyadic residue of the complement and its two possible signs modulo
`53^b` force a lower bound for its leading coefficient. -/
theorem complement_bound {rows : List (Nat × Nat)} {A k m : Nat}
    (less : k+1 ≤ m) (form : 53^m+1 = 2*A*(rows.map Prod.fst).prod)
    (res : ∀ v ∈ rows, 53^(k+1) ∣ v.1+1) (dyadic : A%524288 = 1) :
    (53*complementC (k+1)-1)*53^k ≤ 2*A := by
  have di : (2*A)%1048576 = 2 := by omega
  have pos : 0 < 53^k := Nat.pow_pos (by decide)
  have apos : 1 < 2*A := by omega
  have inv_ok := lift_inverse (M := 1048576) (by decide) (by decide) (k+1)
  have finish {H : Nat} (hH : complementC (k+1) ≤ H)
      (size : H*53^(k+1) ≤ 2*A+1) : (53*complementC (k+1)-1)*53^k ≤ 2*A := by
    have bound := Nat.le_trans (Nat.mul_le_mul_right (53^(k+1)) hH) size
    rw [Nat.pow_succ] at bound
    rw [show complementC (k+1)*(53^k*53) = 53*complementC (k+1)*53^k by ac_rfl] at bound
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  rcases complement_sign less form res with ⟨H,hH⟩ | ⟨H,hH⟩
  · rw [Nat.mul_comm (53^(k+1)) H] at hH
    have hr : (H*53^(k+1))%1048576 = 1 := by omega
    have r := cancel_residue inv_ok hr
    rw [Nat.one_mul] at r
    have hpos : 0 < H := by cases H <;> simp_all
    apply finish (H := H) _ (by omega)
    apply Nat.max_le.mpr
    exact ⟨hpos, Nat.le_trans (Nat.min_le_left ..) (r ▸ Nat.mod_le H _)⟩
  · rw [Nat.mul_comm (53^(k+1)) H] at hH
    have hr : (H*53^(k+1))%1048576 = 3 := by omega
    have r := cancel_residue inv_ok hr
    have hpos : 0 < H := by cases H <;> simp_all
    apply finish (H := H) _ (by omega)
    apply Nat.max_le.mpr
    exact ⟨hpos, Nat.le_trans (Nat.min_le_right ..) (r ▸ Nat.mod_le H _)⟩

end SeedDyadicCoefficients


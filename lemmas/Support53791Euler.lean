import Support53791Prune
import Force8191Euler
import SupportContinuationMass

/-! Transfer one physical Euler balance and one reciprocal estimate on its large
primes to all intervals of the 53791 certificate. -/

namespace Erdos1052.Support53791

open Force8191Euler (eulerNum mass)

private abbrev unit : Nat := 10^18
private abbrev threshold : Nat := 2^64

/-- The two actual exceptional prime powers, the physical tail, and its
reciprocal sum at an arbitrary common denominator. The bound on that sum is
unrounded and is required only at the actual count of small primes. -/
structure EulerWitness (ps : List Nat) (actual : Nat) where
  binary : Nat
  prime41 : Nat
  tail : List Nat
  common : Nat
  charge : Nat → Nat
  binaryLower : threshold ≤ binary
  prime41Lower : threshold ≤ prime41
  catalogueRange : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 10^12
  tailRange : ∀ p ∈ tail, 10^12 < p
  commonPos : 0 < common
  chargeExact : ∀ p ∈ tail, (p-1)*charge p = common
  tailBound : mass charge tail * tailDenominator ≤ common * tailNumerator (coreCount ps actual)
  balance : coreNum ps actual * ((binary+1)*(prime41+1)) * eulerNum tail =
    2 * coreDen ps actual * (binary*prime41) * tail.prod

def PhysicalEuler (ps : List Nat) (actual : Nat) : Prop := Nonempty (EulerWitness ps actual)

private theorem shifted_sub {a b : Nat} (h : Sub a b) : Sub (a/2) (b/2) := by
  apply sub_iff.mpr
  intro i hi
  change (b/2).testBit i = true
  rw [Nat.testBit_div_two]
  apply sub_apply h (i:=i+1)
  simpa only [Has, Nat.testBit_div_two] using hi

private theorem small_sublist (ps : List Nat) {a b : Nat} (h : Sub a b) :
    (smallPrimes ps a).Sublist (smallPrimes ps b) := by
  induction ps generalizing a b with
  | nil => exact .slnil
  | cons p ps ih =>
    have rest := ih (shifted_sub h)
    by_cases ha : a%2=1
    · have hb := Nat.mod_two_eq_one_iff_testBit_zero.mpr
        (sub_apply h (Nat.mod_two_eq_one_iff_testBit_zero.mp ha))
      simpa only [smallPrimes, if_pos ha, if_pos hb] using rest.cons_cons p
    · by_cases hb : b%2=1
      · simpa only [smallPrimes, if_neg ha, if_pos hb] using rest.cons p
      · simpa only [smallPrimes, if_neg ha, if_neg hb] using rest

private theorem in_catalogue (ps : List Nat) (m p : Nat) (hp : p ∈ smallPrimes ps m) : p ∈ ps := by
  induction ps generalizing m with
  | nil => simp [smallPrimes] at hp
  | cons q qs ih =>
    by_cases h : m%2=1
    · simp only [smallPrimes, if_pos h, List.mem_cons] at hp
      exact hp.elim (fun e => by simp [e]) (fun hx => by simp [ih (m/2) hx])
    · simp only [smallPrimes, if_neg h] at hp
      exact List.mem_cons_of_mem _ (ih (m/2) hp)

/-- Factor a sublist out of both unreduced Euler products while retaining its
complement's exact mass. This works equally for lists with repeated values. -/
private theorem split_products {xs ys : List Nat} (h : xs.Sublist ys) :
    ∃ rest : List Nat, (∀ p ∈ rest, p ∈ ys) ∧
      eulerNum ys = eulerNum xs * eulerNum rest ∧
      ys.prod = xs.prod * rest.prod ∧ mass cost ys = mass cost xs + mass cost rest := by
  induction h with
  | slnil => exact ⟨[], by simp, by simp [eulerNum], by simp, by simp [mass]⟩
  | @cons xs ys p h ih =>
    obtain ⟨r,mem,num,den,w⟩ := ih
    refine ⟨p::r, ?_, ?_, ?_, ?_⟩
    · intro q qmem
      rcases List.mem_cons.mp qmem with e|m
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem _ (mem q m)
    · change (p+1)*eulerNum ys = eulerNum xs*((p+1)*eulerNum r)
      rw [num]; ac_rfl
    · change p*ys.prod = xs.prod*(p*r.prod)
      rw [den]; ac_rfl
    · change cost p+mass cost ys = mass cost xs+(cost p+mass cost r)
      rw [w]; omega
  | @cons_cons xs ys p h ih =>
    obtain ⟨r,mem,num,den,w⟩ := ih
    refine ⟨r, fun q m => List.mem_cons_of_mem _ (mem q m), ?_, ?_, ?_⟩
    · change (p+1)*eulerNum ys = ((p+1)*eulerNum xs)*eulerNum r
      rw [num]; ac_rfl
    · change p*ys.prod = (p*xs.prod)*r.prod
      rw [den]; ac_rfl
    · change cost p+mass cost ys = (cost p+mass cost xs)+mass cost r
      rw [w]; omega

private theorem euler_ge (xs : List Nat) : xs.prod ≤ eulerNum xs := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons p ps ih => exact Nat.mul_le_mul (Nat.le_add_right p 1) ih

private theorem round_up (a d : Nat) (hd : 0<d) : a ≤ ((a+d-1)/d)*d := by
  have eq := Nat.div_add_mod (a+d-1) d
  have lt := Nat.mod_lt (a+d-1) hd
  rw [Nat.mul_comm] at eq
  omega

private theorem cost_cover {p : Nat} (hp : 2 ≤ p) : unit ≤ p * cost p := by
  have h := round_up unit (p-1) (by omega)
  have eq : unit+(p-1)-1 = 10^18+p-2 := by dsimp [unit]; omega
  rw [eq, Nat.mul_comm] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.sub_le p 1))

private theorem num_mono {m n : Nat} (h : m ≤ n) : tailNumerator m ≤ tailNumerator n := by
  unfold tailNumerator
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h))) _) _

private theorem tail_units {ps actual hi} (w : EulerWitness ps actual) (hb : Sub actual hi) :
    unit * mass w.charge w.tail ≤ tailCeil (coreCount ps hi) * w.common := by
  let n := coreCount ps hi
  have hc : coreCount ps actual ≤ n := (small_sublist ps hb).length_le
  have hd : 0 < tailDenominator := by decide +kernel
  have hr := round_up (unit*tailNumerator n) tailDenominator hd
  change unit*tailNumerator n ≤ tailCeil n*tailDenominator at hr
  apply Nat.le_of_mul_le_mul_left (c:=tailDenominator) _ hd
  calc
    _ = unit*(mass w.charge w.tail*tailDenominator) := by ac_rfl
    _ ≤ unit*(w.common*tailNumerator (coreCount ps actual)) := Nat.mul_le_mul_left _ w.tailBound
    _ ≤ unit*(w.common*tailNumerator n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (num_mono hc))
    _ = (unit*tailNumerator n)*w.common := by ac_rfl
    _ ≤ (tailCeil n*tailDenominator)*w.common := Nat.mul_le_mul_right _ hr
    _ = _ := by ac_rfl

private theorem tail_product {ps actual hi} (w : EulerWitness ps actual) (hb : Sub actual hi) :
    (unit-tailCeil (coreCount ps hi))*eulerNum w.tail ≤ unit*w.tail.prod := by
  have h := Force8191Euler.product_bound w.tail w.common w.charge (fun q hq => by
    calc
      w.common = (q-1)*w.charge q := (w.chargeExact q hq).symm
      _ ≤ q*w.charge q := Nat.mul_le_mul_right _ (Nat.sub_le q 1))
  have coverage := tail_units w hb
  have rat : w.common*(unit-tailCeil (coreCount ps hi)) ≤ unit*(w.common-mass w.charge w.tail) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm w.common unit, Nat.mul_comm w.common (tailCeil _)]
    exact Nat.sub_le_sub_left coverage _
  apply Nat.le_of_mul_le_mul_left (c:=w.common) _ w.commonPos
  calc
    _ = (w.common*(unit-tailCeil (coreCount ps hi)))*eulerNum w.tail := by ac_rfl
    _ ≤ (unit*(w.common-mass w.charge w.tail))*eulerNum w.tail := Nat.mul_le_mul_right _ rat
    _ = unit*((w.common-mass w.charge w.tail)*eulerNum w.tail) := by ac_rfl
    _ ≤ unit*(w.common*w.tail.prod) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

/-- Prepend known factors to an already bounded residual product. -/
private theorem prepend (xs : List Nat) {U N D : Nat}
    (cap : (unit-U)*N ≤ unit*D) (allowed : ∀ p ∈ xs, 2 ≤ p) :
    (unit-(mass cost xs+U))*(eulerNum xs*N) ≤ unit*(xs.prod*D) := by
  induction xs with
  | nil => simpa [mass,eulerNum] using cap
  | cons p ps ih =>
    have tail := ih (fun q hq => allowed q (List.mem_cons_of_mem _ hq))
    have cover := cost_cover (allowed p (by simp))
    let u := mass cost ps+U
    let x := unit-(cost p+u)
    have step : x*(p+1) ≤ (unit-u)*p := by
      by_cases enough : cost p+u ≤ unit
      · have eq : unit-u=x+cost p := by dsimp [x]; omega
        rw [eq,Nat.add_mul,Nat.mul_add_one,Nat.mul_comm (cost p)]
        have hx : x ≤ unit := Nat.sub_le .. 
        omega
      · have z : x=0 := by dsimp [x]; omega
        simp [z]
    change (unit-(cost p+mass cost ps+U))*(((p+1)*eulerNum ps)*N) ≤ unit*((p*ps.prod)*D)
    rw [Nat.add_assoc]
    calc
      _ = (x*(p+1))*(eulerNum ps*N) := by dsimp [x,u]; ac_rfl
      _ ≤ ((unit-u)*p)*(eulerNum ps*N) := Nat.mul_le_mul_right _ step
      _ = p*((unit-u)*(eulerNum ps*N)) := by ac_rfl
      _ ≤ p*(unit*(ps.prod*D)) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl

private theorem ex_le {a b : Nat} (ha : threshold ≤ a) (hb : threshold ≤ b) :
    ((a+1)*(b+1))*threshold^2 ≤ (threshold+1)^2*(a*b) := by
  have term (t : Nat) (ht : threshold ≤ t) : (t+1)*threshold ≤ (threshold+1)*t := by
    rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm t]; omega
  calc
    _ = ((a+1)*threshold)*((b+1)*threshold) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ ((threshold+1)*a)*((threshold+1)*b) := Nat.mul_le_mul (term a ha) (term b hb)
    _ = _ := by rw [Nat.pow_two]; ac_rfl

private theorem split_balance {ps actual lo} (w : EulerWitness ps actual) (rest : List Nat)
    (num : coreNum ps actual = coreNum ps lo * eulerNum rest)
    (den : coreDen ps actual = coreDen ps lo * rest.prod) :
    coreNum ps lo * ((w.binary+1)*(w.prime41+1)) * (eulerNum rest*eulerNum w.tail) =
    2*coreDen ps lo*(w.binary*w.prime41)*(rest.prod*w.tail.prod) := by
  have h := w.balance
  rw [num,den] at h
  calc
    _ = (coreNum ps lo*eulerNum rest)*((w.binary+1)*(w.prime41+1))*eulerNum w.tail := by ac_rfl
    _ = _ := h
    _ = _ := by ac_rfl

private theorem positive_core {ps actual} (w : EulerWitness ps actual) (m : Nat) :
    0 < coreDen ps m :=
  List.prod_pos_iff_forall_pos_nat.mpr (fun p hp => by
    have h := (w.catalogueRange p (in_catalogue ps m p hp)).1
    omega)

theorem core_lt_two {ps actual lo} (hp : PhysicalEuler ps actual) (hlo : Sub lo actual) :
    coreNum ps lo < 2*coreDen ps lo := by
  obtain ⟨w⟩ := hp
  obtain ⟨r,mem,num,den,_⟩ := split_products (small_sublist ps hlo)
  have bal := split_balance w r num den
  have hr : 0<r.prod := List.prod_pos_iff_forall_pos_nat.mpr fun p h => by
    have hz := (w.catalogueRange p (in_catalogue _ _ _ (mem p h))).1
    omega
  have ht : 0<w.tail.prod := List.prod_pos_iff_forall_pos_nat.mpr fun p h =>
    Nat.lt_trans (by decide : 0<10^12) (w.tailRange p h)
  have strict : w.binary*w.prime41 < (w.binary+1)*(w.prime41+1) := by
    rw [Nat.mul_add_one,Nat.add_one_mul]; omega
  apply Nat.lt_of_not_ge
  intro over
  have lt := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left strict
    (Nat.mul_pos (by decide : 0<2) (positive_core w lo))) (Nat.mul_pos hr ht)
  have endle : (2*coreDen ps lo)*((w.binary+1)*(w.prime41+1))*(r.prod*w.tail.prod) ≤
      coreNum ps lo*((w.binary+1)*(w.prime41+1))*(eulerNum r*eulerNum w.tail) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ over) (Nat.mul_le_mul (euler_ge r) (euler_ge w.tail))
  rw [bal] at endle
  exact Nat.not_lt_of_ge endle lt

theorem short_impossible {ps actual lo hi} (hp : PhysicalEuler ps actual)
    (hlo : Sub lo actual) (hhi : Sub actual hi)
    (cut : coreNum ps lo * (2^64+1)^2 * 10^18 <
      (2*coreDen ps lo*(2^64)^2)*(10^18-budget ps lo hi)) : False := by
  obtain ⟨w⟩ := hp
  obtain ⟨r,mem,num,den,wgt⟩ := split_products (small_sublist ps hlo)
  obtain ⟨_,_,_,_,wgtHi⟩ := split_products (small_sublist ps hhi)
  have m : mass cost r + tailCeil (coreCount ps hi) ≤ budget ps lo hi := by
    unfold budget coreMass
    change mass cost _ = mass cost _ + mass cost _ at wgtHi wgt
    dsimp [mass] at wgtHi wgt ⊢
    omega
  have allowed (p) (h : p∈r) := (w.catalogueRange p (in_catalogue _ _ _ (mem p h))).1
  have bound := prepend r (tail_product w hhi) allowed
  have cap := Nat.le_trans (Nat.mul_le_mul_right (eulerNum r*eulerNum w.tail) (Nat.sub_le_sub_left m unit)) bound
  have hr : 0<r.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun p h => by have hz := allowed p h; omega)
  have ht : 0<w.tail.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun p h =>
    Nat.lt_trans (by decide : 0<10^12) (w.tailRange p h))
  have hx : 0<w.binary*w.prime41 := Nat.mul_pos
    (Nat.lt_of_lt_of_le (by decide : 0<threshold) w.binaryLower)
    (Nat.lt_of_lt_of_le (by decide : 0<threshold) w.prime41Lower)
  exact SupportContinuationMass.exclude (Nat.mul_pos hr ht) hx cap
    (ex_le w.binaryLower w.prime41Lower) cut (split_balance w r num den)

theorem physicalGates {ps actual} (hp : PhysicalEuler ps actual) : GateSound actual (gatesFor ps) where
  over _ _ h k := Nat.not_le_of_gt (core_lt_two hp h.1) (of_decide_eq_true k)
  short _ _ h k := short_impossible hp h.1 h.2 (of_decide_eq_true k)

end Erdos1052.Support53791

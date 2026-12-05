import Init

namespace VegaUniform

/-- Sum of a function over the natural indices strictly below the bound. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n

private theorem sum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sum_terminal_zero (f : Nat → Nat) (n k : Nat)
    (hkn : k ≤ n) (h : ∀ i, k ≤ i → i < n → f i = 0) :
    sumN f n = sumN f k := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases e : k = n+1
    · simp [e]
    · rw [sumN, h n (by omega) (by omega), Nat.add_zero]
      exact ih (by omega) (fun i hi hj => h i hi (by omega))

private theorem sum_prefix (c k n : Nat) :
    sumN (fun p => if p < k then c else 0) n = min k n * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, ih]
    by_cases h : n < k
    · simp [h, Nat.min_eq_right (by omega : n ≤ k),
        Nat.min_eq_right (by omega : n+1 ≤ k), Nat.succ_mul]
    · simp [h, Nat.min_eq_left (by omega : k ≤ n),
        Nat.min_eq_left (by omega : k ≤ n+1)]

/-- Registered clockwise edge test on the Andrásfai core. -/
def coreEdge (d p q : Nat) : Prop :=
  d ≤ (q + (3*d-1) - p) % (3*d-1) ∧ (q + (3*d-1) - p) % (3*d-1) ≤ 2*d-1

instance (d p q : Nat) : Decidable (coreEdge d p q) := by unfold coreEdge; infer_instance

theorem edge_in_prefix (d p q : Nat) (hd : 2 ≤ d) (hp : p < q) (hq : q < 2*d) :
    coreEdge d p q ↔ p + d ≤ q := by
  have he : q + (3*d-1) - p = q-p + (3*d-1) := by omega
  have hlt : q-p < 3*d-1 := by omega
  simp only [coreEdge, he, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  omega

/-- Doubled occupancies of a prefix with k full vertices and a final b half-units. -/
def occ (k b p : Nat) := if p < k then 2 else if p = k then b else 0

private theorem occ_before (k b p : Nat) (h : p < k) : occ k b p = 2 := by
  simp [occ, h]

private theorem occ_after (k b p : Nat) (h : k < p) : occ k b p = 0 := by
  simp [occ, Nat.not_lt.mpr (by omega : k ≤ p), Nat.ne_of_gt h]

def coreRow (d k b q : Nat) := sumN (fun p =>
  if coreEdge d p q then occ k b p * occ k b q else 0) q

private theorem count_row (d k b q : Nat) (hd : 2 ≤ d) (hq : q < 2*d) (hk : q ≤ k) :
    coreRow d k b q = (q+1-d) * (2 * occ k b q) := by
  unfold coreRow
  calc
    _ = sumN (fun p => if p < q+1-d then 2 * occ k b q else 0) q := by
      apply sum_congr
      intro p hp
      have he : coreEdge d p q ↔ p < q+1-d := (edge_in_prefix d p q hd hp hq).trans (by omega)
      by_cases hit : p < q+1-d
      · simp only [if_pos hit, if_pos (he.mpr hit), occ_before k b p (by omega)]
      · simp only [if_neg hit, if_neg (fun h => hit (he.mp h))]
    _ = _ := by rw [sum_prefix, Nat.min_eq_left (by omega : q+1-d ≤ q)]

private theorem inactive_row (d k b q : Nat) (h : k < q) : coreRow d k b q = 0 := by
  unfold coreRow
  calc
    _ = sumN (fun _ => 0) q := by
      apply sum_congr
      intro p _
      simp [occ_after k b q h]
    _ = 0 := by
      have hz (n : Nat) : sumN (fun _ => 0) n = 0 := by induction n <;> simp_all [sumN]
      exact hz q

/-- The doubled energy on unordered pairs of all core vertices. -/
def coreCost (d k b : Nat) := sumN (coreRow d k b) (3*d-1)

private theorem triangle (d j : Nat) :
    2 * sumN (fun q => (q+1-d)*4) (d+j) = 4*j*(j+1) := by
  induction j with
  | zero =>
    have hh : sumN (fun q => (q+1-d)*4) d = sumN (fun _ => 0) d := by
      apply sum_congr
      intro i hi
      have h : i+1-d = 0 := by omega
      simp [h]
    have hz (n : Nat) : sumN (fun _ => 0) n = 0 := by induction n <;> simp_all [sumN]
    simp [hh, hz]
  | succ j ih =>
    change 2 * (sumN (fun q => (q+1-d)*4) (d+j) + ((d+j)+1-d)*4) = _
    rw [Nat.mul_add, ih]
    have h : d+j+1-d = j+1 := by omega
    rw [h]
    grind

theorem core_cost_formula (d k b : Nat) (hd : 2 ≤ d) (hk : d ≤ k) (hbound : k < 2*d) :
    2 * coreCost d k b = 4*(k-d)*(k-d+1) + 4*(k+1-d)*b := by
  unfold coreCost
  rw [sum_terminal_zero (coreRow d k b) (3*d-1) (k+1) (by omega)
        (fun i hi _ => inactive_row d k b i (by omega)), sumN]
  have full : sumN (coreRow d k b) k = sumN (fun q => (q+1-d)*4) k := by
    apply sum_congr
    intro q hq
    rw [count_row d k b q hd (by omega) (by omega), occ_before k b q hq]
  have ht := triangle d (k-d)
  have hh : d+(k-d) = k := by omega
  rw [hh] at ht
  rw [Nat.mul_add, full, ht, count_row d k b k hd hbound (by omega)]
  simp only [occ, Nat.lt_irrefl, if_false, if_true]
  grind

def crossEdge (d p t : Nat) : Prop :=
  ((t=0 ∨ t=3) ∧ p<d) ∨ ((t=4 ∨ t=1) ∧ d≤p ∧ p<2*d) ∨
  ((t=2 ∨ t=5) ∧ 2*d≤p)

instance (d p t : Nat) : Decidable (crossEdge d p t) := by unfold crossEdge; infer_instance

def exteriorEdge (a b : Nat) : Prop :=
  (a<6 ∧ b<6 ∧ ((a+1)%6=b ∨ (b+1)%6=a)) ∨
  (a=6 ∧ (b=0 ∨ b=4 ∨ b=2 ∨ b=7)) ∨ (b=6 ∧ (a=0 ∨ a=4 ∨ a=2 ∨ a=7)) ∨
  (a=7 ∧ (b=3 ∨ b=1 ∨ b=5 ∨ b=6)) ∨ (b=7 ∧ (a=3 ∨ a=1 ∨ a=5 ∨ a=6))

instance (a b : Nat) : Decidable (exteriorEdge a b) := by unfold exteriorEdge; infer_instance

def ext (t : Nat) := if t=2 ∨ t=5 ∨ t=6 then 2 else 0
def full (d : Nat) := (3*d+1)/2
def part (d : Nat) := (3*d+1)%2

def crossCost (d : Nat) := sumN (fun p => sumN (fun t =>
  if crossEdge d p t then occ (full d) (part d) p * ext t else 0) 8) (3*d-1)
def exteriorCost := sumN (fun t => sumN (fun u => if exteriorEdge u t then ext u * ext t else 0) t) 8
def totalCost (d : Nat) := coreCost d (full d) (part d) + crossCost d + exteriorCost
def selectedMass (d : Nat) :=
  sumN (occ (full d) (part d)) (3*d-1) + sumN ext 8

private theorem zero_sum (f : Nat → Nat) (n : Nat) (hf : ∀ i, i<n → f i=0) :
    sumN f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumN f n + f n = 0
    rw [ih (fun i hi => hf i (by omega)), hf n (by omega)]

theorem cross_zero (d : Nat) (hd : 2 ≤ d) : crossCost d = 0 := by
  apply zero_sum
  intro p _
  apply zero_sum
  intro t _
  by_cases inside : p ≤ full d
  · have hp : p < 2*d := by unfold full at inside; omega
    by_cases selected : t=2 ∨ t=5 ∨ t=6
    · have hx : ¬crossEdge d p t := by unfold crossEdge; omega
      rw [if_neg hx]
    · simp [ext, selected]
  · simp [occ_after (full d) (part d) p (by omega)]

theorem mass_identity (d : Nat) (hd : 2 ≤ d) : selectedMass d = 3*d+7 := by
  let k := full d
  let b := part d
  have hk : k < 3*d-1 := by dsimp [k, full]; omega
  have he : sumN ext 8 = 6 := by decide
  change sumN (occ k b) (3*d-1) + sumN ext 8 = _
  rw [he, sum_terminal_zero (occ k b) (3*d-1) (k+1) (by omega)
    (fun i hi _ => occ_after k b i (by omega)), sumN]
  have hfull : sumN (occ k b) k = sumN (fun p => if p<k then 2 else 0) k := by
    apply sum_congr
    intro i hi
    simp [occ, hi]
  rw [hfull, sum_prefix]
  simp only [Nat.min_self, occ, Nat.lt_irrefl, if_false, if_true]
  dsimp [k,b,full,part]
  omega

theorem capacities (d p t : Nat) : occ (full d) (part d) p ≤ 2 ∧ ext t ≤ 2 := by
  constructor
  · unfold occ part; split <;> first | omega | (split <;> omega)
  · unfold ext; split <;> omega

theorem cost_identity (d : Nat) (hd : 2 ≤ d) :
    2 * totalCost d = d*d+4*d+11+(1-d%2) := by
  have he : exteriorCost = 4 := by decide
  unfold totalCost
  rw [cross_zero d hd, he, Nat.add_zero, Nat.mul_add, core_cost_formula d (full d) (part d) hd
    (by unfold full; omega) (by unfold full; omega)]
  let a := d/2
  by_cases even : d%2=0
  · have h : d=2*a := by dsimp [a]; omega
    have hk : full d-d=a := by unfold full; omega
    have hk' : full d+1-d=a+1 := by unfold full; omega
    have hb : part d=1 := by unfold part; omega
    rw [hk, hk', hb, even, h]; grind
  · have ho : d%2=1 := by omega
    have h : d=2*a+1 := by dsimp [a]; omega
    have hk : full d-d=a+1 := by unfold full; omega
    have hk' : full d+1-d=a+2 := by unfold full; omega
    have hb : part d=0 := by unfold part; omega
    rw [hk, hk', hb, ho, h]; grind

/-- A feasible fractional half whose unordered normalized edge cost is at most 3/169.
The doubled occupancies have total 3d+7, and their density denominator is 4(3d+7)^2. -/
theorem uniform_sparse_half (d : Nat) (hd : 2 ≤ d) :
    selectedMass d = 3*d+7 ∧
    (∀ p t : Nat, occ (full d) (part d) p ≤ 2 ∧ ext t ≤ 2) ∧
    169 * totalCost d ≤ 12 * ((3*d+7)*(3*d+7)) := by
  refine ⟨mass_identity d hd, capacities d, ?_⟩
  have hc := cost_identity d hd
  have ha : 2*totalCost d ≤ d*d+4*d+12 := by omega
  have hx : d = (d-2)+2 := by omega
  have factor : 24*((3*d+7)*(3*d+7)) =
      169*(d*d+4*d+12) + (d-2)*(47*d+426) := by
    generalize hv : d-2 = v
    have hv' : d = v+2 := by omega
    rw [hv']; grind
  omega


end VegaUniform
#print axioms VegaUniform.uniform_sparse_half
#print axioms VegaUniform.cost_identity

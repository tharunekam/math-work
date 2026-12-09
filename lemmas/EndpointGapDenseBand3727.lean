module

public import EndpointGapPopulation3727
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-! Specialization of the finite bound to the exponent band between 1 and 3/2. -/

@[expose] public section

namespace EndpointGapDenseBand

open Finset EndpointGapInvolution EndpointGapPopulation

/-- The labels in the (1, 3/2) band from the registered density premise. -/
def bandLabels (b : Nat → Nat) (H : Nat) : Finset Nat :=
  (Icc 1 H).filter (fun d => d ^ 2 < b d ^ 2 ∧ b d ^ 2 < d ^ 3)

/-- Remove the finitely many labels below the offset cutoff. -/
def remoteBand (b : Nat → Nat) (H K : Nat) : Finset Nat :=
  (bandLabels b H).filter (fun d => cutoff b K < d)

private theorem trim {b : Nat → Nat} {H K : Nat} :
    (bandLabels b H).card ≤ (remoteBand b H K).card + cutoff b K := by
  classical
  have small : ((bandLabels b H).filter (fun d => ¬ cutoff b K < d)).card ≤ cutoff b K := by
    have sub : (bandLabels b H).filter (fun d => ¬ cutoff b K < d) ⊆ Icc 1 (cutoff b K) := by
      intro d hd
      obtain ⟨mem,below⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp mem).1).1, Nat.le_of_not_gt below⟩
    simpa using card_le_card sub
  have split := card_filter_add_card_filter_not (s := bandLabels b H) (fun d => cutoff b K < d)
  change (bandLabels b H).card ≤ ((bandLabels b H).filter (fun d => cutoff b K < d)).card + _
  omega

private theorem endpoints {b : Nat → Nat} {n K d : Nat} (hd : d ∈ remoteBand b (n^4) K) :
    0 < d ∧ d ≤ n^4 ∧ cutoff b K < b d ∧ b d ≤ n^6 := by
  obtain ⟨mem,above⟩ := mem_filter.mp hd
  obtain ⟨range,lower,upper⟩ := mem_filter.mp mem
  obtain ⟨positive,cap⟩ := mem_Icc.mp range
  have rise : d < b d := by
    apply Nat.lt_of_not_ge
    intro rev
    exact (Nat.not_le_of_gt lower) (Nat.pow_le_pow_left rev 2)
  have cap₃ := Nat.pow_le_pow_left cap 3
  have exp : (n^4)^3 = (n^6)^2 := by simp only [← Nat.pow_mul]
  rw [exp] at cap₃
  have top : b d ≤ n^6 := by
    apply Nat.le_of_not_gt
    intro exceed
    have contradiction := Nat.pow_le_pow_left (Nat.le_of_lt exceed) 2
    omega
  exact ⟨positive,cap,above.trans rise,top⟩

/-- At each fourth-power horizon where the numerical error is small, there are
many nonfixed exchanges between gap labels in the specified exponent band. -/
theorem many_at_fourth_powers {b : Nat → Nat} (code : Consistent b) {c n K T : Nat}
    (density : n^4 ≤ c * (bandLabels b (n^4)).card)
    (room : c * (n^4/(K+1)+1 + cutoff b K + K*(2*(Nat.sqrt (2*n^6)+1)) + T) < n^4) :
    T < ((nearPairs (remoteBand b (n^4) K) K).filter (fun p => ¬ fixedAt b p)).card := by
  have total := nonfixed_population (b := b) (K := K) (H := n^4) (B := n^6) code
    (fun _ hd => endpoints hd)
  have remove := trim (b := b) (H := n^4) (K := K)
  have costing := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 (marksTo_card_le code (n^6)))
  by_contra few
  have bound : (bandLabels b (n^4)).card ≤
      n^4/(K+1)+1 + cutoff b K + K*(2*(Nat.sqrt (2*n^6)+1)) + T := by omega
  exact (Nat.not_le_of_gt room) (density.trans (Nat.mul_le_mul_left c bound))



/-- With `K = 4c`, the bin term consumes at most a quarter of the quartic
budget. All remaining terms together are bounded by a fixed multiple of the cube. -/
theorem power_room_with_reserve {c K C T n : Nat} (hK : K = 4 * c)
    (large : 4 * (c * (1 + C + T + K * 6)) < n) :
    c * ((n ^ 4 / (K + 1) + 1) + C + K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) + T + n ^ 4 / (K + 1)) <
      n ^ 4 := by
  let u := n ^ 3
  let q := n ^ 4 / (K + 1)
  let M := c * (1 + C + T + K * 6)
  let tail := 1 + C + K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) + T
  have hu : 0 < u := Nat.pow_pos (by omega : 0 < n)
  have hbin : 4 * (c * q) ≤ n ^ 4 := by
    calc
      4 * (c * q) = q * (4 * c) := by ac_rfl
      _ ≤ q * (K + 1) := Nat.mul_le_mul_left q (by omega)
      _ ≤ n ^ 4 := Nat.div_mul_le_self _ _
  have sixth : n ^ 6 = u * u := Nat.pow_add n 3 3
  have root : Nat.sqrt (2 * n ^ 6) ≤ 2 * u := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ ≤ 2 * n ^ 6 := Nat.sqrt_le _
      _ = 2 * (u * u) := by rw [sixth]
      _ ≤ 4 * (u * u) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
      _ = (2 * u) * (2 * u) := by
        change (2 * 2) * (u * u) = _
        ac_rfl
  have marked : 2 * (Nat.sqrt (2 * n ^ 6) + 1) ≤ 6 * u := by omega
  have fixed : 1 + C + T ≤ (1 + C + T) * u := Nat.le_mul_of_pos_right _ hu
  have htail : c * tail ≤ M * u := by
    calc
      c * tail ≤ c * ((1 + C + T) * u + K * (6 * u)) := by
        apply Nat.mul_le_mul_left
        have h := Nat.mul_le_mul_left K marked
        dsimp only [tail]
        omega
      _ = c * ((1 + C + T + K * 6) * u) := by rw [Nat.add_mul (1 + C + T) (K * 6) u, Nat.mul_assoc K 6 u]
      _ = M * u := (Nat.mul_assoc _ _ _).symm
  have hsmall : 4 * (c * tail) < n ^ 4 := by
    calc
      4 * (c * tail) ≤ 4 * (M * u) := Nat.mul_le_mul_left 4 htail
      _ = (4 * M) * u := (Nat.mul_assoc _ _ _).symm
      _ < n * u := Nat.mul_lt_mul_of_pos_right large hu
      _ = n ^ 4 := Nat.pow_add_one'.symm
  calc
    _ = c * q + c * tail + c * q := by
      dsimp only [q, tail]
      simp only [Nat.mul_add, Nat.add_assoc]
    _ < n ^ 4 := by omega


/-- A second copy of the bin count can serve as a target growing linearly
in the horizon `n^4`; the threshold now depends only on `c`, `C`, and `K`. -/
theorem power_room_linear {c K C n : Nat} (hK : K = 4 * c)
    (large : 4 * (c * (1 + C + K * 6)) < n) :
    c * ((n ^ 4 / (K + 1) + 1) + C + K * (2 * (Nat.sqrt (2 * n ^ 6) + 1)) +
      n ^ 4 / (K + 1)) < n ^ 4 := by
  simpa only [Nat.add_zero] using
    (power_room_with_reserve (T := 0) hK (by simpa only [Nat.add_zero] using large))


/-- Pairs in the remote exponent band whose exchange is nontrivial. -/
def exchangedPairs (b : Nat → Nat) (H K : Nat) : Finset (Nat × Nat) :=
  (nearPairs (remoteBand b H K) K).filter (fun p => ¬ fixedAt b p)

/-- A positive fraction of the quartic horizon gives nonfixed pairs at bounded
offset for every sufficiently large quartic horizon. -/
theorem linear_population {b : Nat → Nat} (code : Consistent b) {c L : Nat}
    (density : ∀ H ≥ L, H ≤ c * (bandLabels b H).card) :
    ∃ N, ∀ n ≥ N, n^4/(4*c+1) < (exchangedPairs b (n^4) (4*c)).card := by
  let K := 4*c
  refine ⟨max L (4*(c*(1+cutoff b K+K*6))+1), ?_⟩
  intro n hn
  have late : L ≤ n := (Nat.le_max_left _ _).trans hn
  have large : 4*(c*(1+cutoff b K+K*6)) < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_max_right _ _).trans hn)
  exact many_at_fourth_powers code (density _ (late.trans (Nat.le_pow (by decide : 0 < 4))))
    (power_room_linear (K := K) rfl large)

/-- One fixed positive offset accounts for a positive proportion of the quartic
horizon along unboundedly many horizons. Both starting labels of every pair
belong to the original exponent band. -/
theorem recurrent_offset {b : Nat → Nat} (code : Consistent b) {c L : Nat}
    (density : ∀ H ≥ L, H ≤ c * (bandLabels b H).card) :
    ∃ h ∈ Icc 1 (4*c), ∀ J, ∃ n ≥ J, (n^4/(4*c+1))/(4*c) <
      ((exchangedPairs b (n^4) (4*c)).filter (fun p => p.2-p.1 = h)).card := by
  classical
  let K := 4*c
  let colors := Icc 1 K
  let many := fun h n => (n^4/(K+1))/K <
    ((exchangedPairs b (n^4) K).filter (fun p => p.2-p.1 = h)).card
  obtain ⟨L₀,pop⟩ := linear_population code density
  have some_h : ∀ J, ∃ n ≥ J, ∃ h ∈ colors, many h n := by
    intro J
    let n := max J L₀
    refine ⟨n,Nat.le_max_left _ _,?_⟩
    have offsets (p : Nat × Nat) (hp : p ∈ exchangedPairs b (n^4) K) :
        p.2-p.1 ∈ colors := by
      obtain ⟨_,lt,short⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega,short⟩
    have charge : colors.card * ((n^4/(K+1))/K) ≤ n^4/(K+1) := by
      simpa [colors, Nat.mul_comm] using (Nat.div_mul_le_self (n^4/(K+1)) K)
    exact exists_lt_card_fiber_of_mul_lt_card_of_maps_to offsets
      (charge.trans_lt (pop n (Nat.le_max_right _ _)))
  have frequent := (Filter.frequently_atTop.mpr some_h : Filter.Frequently (fun n => ∃ h ∈ colors, many h n) Filter.atTop)
  obtain ⟨h,hh,recur⟩ := (Filter.frequently_exists_finset colors).mp frequent
  exact ⟨h,hh,Filter.frequently_atTop.mp recur⟩

/-- The exponent assumptions are exactly those of the registered H2. The proof
selects (p,q,t) = (2,2,3). -/
theorem recurrent_offset_of_registered_densities {b : Nat → Nat} (code : Consistent b)
    (density : ∀ p q t : Nat, q ≤ p → p < t → t ≤ 2*q →
      ∃ c L : Nat, 0 < c ∧ ∀ H ≥ L, H ≤ c * ((Icc 1 H).filter
        (fun d => d^p < (b d)^q ∧ (b d)^q < d^t)).card) :
    ∃ c > 0, ∃ h ∈ Icc 1 (4*c), ∀ J, ∃ n ≥ J, (n^4/(4*c+1))/(4*c) <
      ((exchangedPairs b (n^4) (4*c)).filter (fun p => p.2-p.1 = h)).card := by
  obtain ⟨c,L,pos,band⟩ := density 2 2 3 (by decide) (by decide) (by decide)
  exact ⟨c,pos,recurrent_offset code (L := L) band⟩

end EndpointGapDenseBand

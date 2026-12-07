import FleetHelpers.UnorderedStarDensity

namespace FleetHelpers.AllRankStars
open Finset FleetHelpers.BoxProductMean FleetHelpers.StarIncidence FleetHelpers.UnorderedStarDensity
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edges_through {r : ℕ} {F : Finset (Finset V)} (hu : ∀ e∈F,e.card=r+1) {C : Finset V}
    (hc : C.card=r) : completions F C 1 = F.filter (C ⊆ ·) := by
  classical
  ext T
  constructor
  · intro ht
    obtain ⟨hsub,h1,hF⟩ := literal.mp ht
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h1
    have mem : z ∈ T \ C := by simp [hz]
    have edge := hF z mem
    have hT : insert z C = T := by
      ext x
      have h : x ∈ T \ C ↔ x = z := by rw [hz,mem_singleton]
      simp only [mem_sdiff] at h
      simp only [mem_insert]
      by_cases hx : x ∈ C
      · simp [hx,hsub hx]
      · simp [hx] at h ⊢
        exact h.symm
    exact mem_filter.mpr ⟨hT ▸ edge,hsub⟩
  · intro ht
    obtain ⟨hf,hsub⟩ := mem_filter.mp ht
    have h1 : (T \ C).card = 1 := by rw [card_sdiff_of_subset hsub,hu T hf,hc] <;> omega
    refine literal.mpr ⟨hsub,h1,?_⟩
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h1
    intro x hx
    have ex : x=z := by simpa only [hz,mem_singleton] using hx
    subst x
    have hT : insert z C = T := by
      ext y
      have h : y ∈ T \ C ↔ y = z := by rw [hz,mem_singleton]
      simp only [mem_sdiff] at h
      simp only [mem_insert]
      by_cases hy : y ∈ C
      · simp [hy,hsub hy]
      · simp [hy] at h ⊢
        exact h.symm
    rwa [hT]

theorem sum_links (r : ℕ) (F : Finset (Finset V)) (hu : ∀ e∈F,e.card=r+1) :
    (∑ C∈univ.powersetCard r,(leaves F C).card) = (r+1) * F.card := by
  classical
  have row (C : Finset V) (hC : C ∈ univ.powersetCard r) :
      (leaves F C).card = ∑ t∈F,if C ⊆ t then 1 else 0 := by
    have h := completion_count F C 1
    rw [edges_through hu (mem_powersetCard.mp hC).2,Nat.choose_one_right] at h
    rw [← h]
    simp
  rw [sum_congr rfl row,sum_comm]
  have col (T : Finset V) (ht : T ∈ F) :
      (∑ C∈univ.powersetCard r,if C ⊆ T then 1 else 0) = r+1 := by
    have eq : (univ.powersetCard r).filter (· ⊆ T) = T.powersetCard r := by
      ext C
      simp [Finset.mem_powersetCard,and_comm]
    rw [← sum_filter,eq]
    simp [hu T ht,Nat.choose_succ_self_right]
  rw [sum_congr rfl col]
  simp [Nat.mul_comm]


theorem link_le (r : ℕ) (F : Finset (Finset V)) {C : Finset V} (hc : C.card=r) :
    (leaves F C).card ≤ Fintype.card V-r := by
  have h := card_union_of_disjoint (separate (F:=F) (C:=C)
    (show leaves F C ⊆ leaves F C from fun _ ha => ha))
  have cap := (C ∪ leaves F C).card_le_univ
  rw [h,hc] at cap
  omega

theorem collision {d m : ℕ} (s : ℕ) (hd : d≤m) :
    d^(s+1) ≤ d.descFactorial (s+1)+(s+1).choose 2*m^s := by
  by_cases hs : s+1≤d
  · have bound := FleetHelpers.Erdos712.falling_factorial_collision_bound d (s+1) hs
    have aux : d*(d^(s+1)) ≤ d*(d.descFactorial (s+1)+(s+1).choose 2*d^s) := by
      simp only [pow_succ] at bound ⊢
      nlinarith only [bound]
    exact (Nat.le_of_mul_le_mul_left aux (by omega : 0<d)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd s)) _)
  · have cap : d≤(s+1).choose 2 := by
      have h : (s+1).choose 2 = s+s.choose 2 := by simpa using Nat.choose_succ_succ s 1
      omega
    calc
      d^(s+1) = d*d^s := by rw [pow_succ,Nat.mul_comm]
      _ ≤ (s+1).choose 2*m^s := Nat.mul_le_mul cap (Nat.pow_le_pow_left hd s)
      _ ≤ _ := by omega

theorem normalized {d m k : ℕ} (hm : 0<m) (hk : k≤m) (hd : d≤m) :
    ((d:ℝ)/(m:ℝ))^k ≤ (d.choose k:ℝ)/(m.choose k:ℝ)+(k.choose 2:ℝ)/(m:ℝ) := by
  cases k with
  | zero => simp
  | succ s =>
    have hpos : (0:ℝ)<m := by exact_mod_cast hm
    have hpow : (0:ℝ)<(m:ℝ)^(s+1) := pow_pos hpos _
    have hchoose : (0:ℝ)<m.choose (s+1) := by exact_mod_cast Nat.choose_pos hk
    have count : (d:ℝ)^(s+1) ≤ (d.descFactorial (s+1):ℝ)+((s+1).choose 2:ℝ)*(m:ℝ)^s := by
      exact_mod_cast collision s hd
    have smaller : (d.descFactorial (s+1):ℝ)/(m:ℝ)^(s+1) ≤
        (d.choose (s+1):ℝ)/(m.choose (s+1):ℝ) := by
      apply (div_le_div_iff₀ hpow hchoose).mpr
      have h := Nat.descFactorial_le_pow m (s+1)
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h
      have hh : ((s+1).factorial:ℝ)*(m.choose (s+1):ℝ)≤(m:ℝ)^(s+1) := by exact_mod_cast h
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤d.choose (s+1) by positivity)]
    rw [div_pow]
    calc
      _ ≤ ((d.descFactorial (s+1):ℝ)+((s+1).choose 2:ℝ)*(m:ℝ)^s)/(m:ℝ)^(s+1) :=
        div_le_div_of_nonneg_right count hpow.le
      _ = (d.descFactorial (s+1):ℝ)/(m:ℝ)^(s+1)+((s+1).choose 2:ℝ)/(m:ℝ) := by
        rw [add_div,pow_succ]
        field_simp [hpos.ne'] <;> ring
      _ ≤ _ := add_le_add_right smaller _

end FleetHelpers.AllRankStars

import TwoSquareGaps

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace A154258.TwoSquareGaps

def Edge (m h d : ℕ) : Prop :=
  ∃ p, Witness (m^2+2) p ∧ Witness (m^2+h) p ∧ p+d=m^2

private theorem edges {m : ℕ} (odd : Odd m) (cap : 54 ≤ m^2) :
    (Edge m 27 8 ↔ (m^2-8).Prime) ∧
    (Edge m 11 24 ↔ (m^2-24).Prime) ∧
    (Edge m 11 54 ↔ (m^2-54).Prime) := by
  constructor
  · constructor
    · rintro ⟨p,w,_,eq⟩
      have same : m^2-8=p := by omega
      rw [same]
      exact w.1
    · intro prime
      have eq : m^2-8+8=m^2 := by omega
      have w := (two_twentyseven m (m^2-8) odd).mpr ⟨prime,eq⟩
      exact ⟨_,w.1,w.2,eq⟩
  constructor
  · constructor
    · rintro ⟨p,w,_,eq⟩
      have same : m^2-24=p := by omega
      rw [same]
      exact w.1
    · intro prime
      have eq : m^2-24+24=m^2 := by omega
      have w := (two_eleven m (m^2-24) odd).mpr ⟨prime,Or.inl eq⟩
      exact ⟨_,w.1,w.2,eq⟩
  · constructor
    · rintro ⟨p,w,_,eq⟩
      have same : m^2-54=p := by omega
      rw [same]
      exact w.1
    · intro prime
      have eq : m^2-54+54=m^2 := by omega
      have w := (two_eleven m (m^2-54) odd).mpr ⟨prime,Or.inr eq⟩
      exact ⟨_,w.1,w.2,eq⟩

def Profile (m : ℕ) (k : Fin 8) : Prop :=
  (Edge m 27 8 ↔ k.val%2=1) ∧ (Edge m 11 24 ↔ k.val/2%2=1) ∧ (Edge m 11 54 ↔ 4 ≤ k.val)

def Numeric (m : ℕ) (k : Fin 8) : Prop :=
  ((m^2-8).Prime ↔ k.val%2=1) ∧ ((m^2-24).Prime ↔ k.val/2%2=1) ∧ ((m^2-54).Prime ↔ 4 ≤ k.val)

instance (m : ℕ) (k : Fin 8) : Decidable (Numeric m k) := by unfold Numeric; infer_instance

theorem profile_iff_numeric {m : ℕ} (odd : Odd m) (cap : 54 ≤ m^2) (k : Fin 8) :
    Profile m k ↔ Numeric m k := by
  obtain ⟨a,b,c⟩ := edges odd cap
  unfold Profile Numeric
  rw [a,b,c]

def first (k : Fin 8) : ℕ := match k.val with
  | 0 => 43
  | 1 => 17
  | 2 => 59
  | 3 => 101
  | 4 => 29
  | 5 => 149
  | 6 => 41
  | _ => 19

theorem eight_exact_minima (k : Fin 8) :
    Nat.Prime (first k) ∧ Profile (first k) k ∧
    ∀ m : ℕ, 17 ≤ m → m < first k → m.Prime → ¬Profile m k := by
  have positive : ∀ j : Fin 8, Nat.Prime (first j) ∧ Odd (first j) ∧
      54 ≤ (first j)^2 ∧ first j ≤ 149 ∧ Numeric (first j) j := by decide +kernel
  have negative : ∀ j : Fin 8, ∀ m : Fin 150, 17 ≤ m.val → m.val < first j → m.val.Prime →
      Odd m.val ∧ ¬Numeric m.val j := by decide +kernel
  obtain ⟨pr,odd,cap,small,code⟩ := positive k
  refine ⟨pr,(profile_iff_numeric odd cap k).mpr code,?_⟩
  intro m lo hi prime facts
  have v : Odd m ∧ ¬Numeric m k := negative k ⟨m,by omega⟩ lo hi prime
  have bound : 17^2≤m^2 := Nat.pow_le_pow_left lo 2
  have capm : 54≤m^2 := by omega
  exact v.2 ((profile_iff_numeric v.1 capm k).mp facts)

#print axioms profile_iff_numeric
#print axioms eight_exact_minima
end A154258.TwoSquareGaps

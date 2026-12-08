module

public import Init

@[expose] public section

namespace Erdos552.QuotientSpectrum

private structure Bounds where
  exterior : Nat
  minComp : Nat
  constantRank : Nat
  alternatingRank : Nat
  zeroRank : Nat

private def bounds : Nat → Bounds
  | 20 => ⟨73,112,30,31,12⟩
  | 22 => ⟨76,134,34,36,12⟩
  | 24 => ⟨80,159,39,40,13⟩
  | 26 => ⟨83,185,43,45,14⟩
  | 28 => ⟨87,214,48,50,15⟩
  | 30 => ⟨91,244,52,54,16⟩
  | 32 => ⟨95,276,57,23,17⟩
  | 34 => ⟨99,311,63,65,18⟩
  | 36 => ⟨103,347,19,70,19⟩
  | 38 => ⟨108,386,73,75,20⟩
  | 40 => ⟨112,426,78,81,21⟩
  | 42 => ⟨116,468,84,86,22⟩
  | 44 => ⟨120,513,90,92,23⟩
  | 46 => ⟨124,559,95,98,24⟩
  | 48 => ⟨129,608,101,104,25⟩
  | 50 => ⟨133,658,107,110,26⟩
  | 52 => ⟨137,710,113,116,27⟩
  | 54 => ⟨141,765,120,123,28⟩
  | 56 => ⟨146,821,126,129,29⟩
  | 58 => ⟨150,880,132,136,30⟩
  | 60 => ⟨154,940,139,45,31⟩
  | 62 => ⟨159,1002,145,149,32⟩
  | 64 => ⟨163,1067,33,156,33⟩
  | 66 => ⟨167,1133,159,162,34⟩
  | 68 => ⟨171,1202,166,169,35⟩
  | 70 => ⟨176,1272,173,176,36⟩
  | _ => ⟨0,0,0,0,0⟩

/-- The two rational trace tests use the nonsquare bound when the indicated
even integer is not one of the even squares in the audited range. -/
abbrev ConstantRankBound (q p r : Nat) : Prop :=
  q*q+q+1 ≤ r*q+p ∧
  (q = 36 ∨ q = 64 ∨ (p-q-1)^2 ≤ r*(r*q+p-(q*q+q+1)))

abbrev AlternatingRankBound (q p r : Nat) : Prop :=
  3*p ≤ r*(q+4) ∧
  (q+4 = 36 ∨ q+4 = 64 ∨ p^2 ≤ r*(r*(q+4)-3*p))

abbrev ExteriorBound (q s : Nat) : Prop :=
  s ≤ 6*q+9 ∧ (2*(q+1)*(s-2*q-2)-s)^2 ≤ s^2*(4*s-3)

private theorem monoConstant (q p a b : Nat) (h : a ≤ b)
    (ha : ConstantRankBound q p a) : ConstantRankBound q p b := by
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right q h) p
  refine ⟨Nat.le_trans ha.1 le,?_⟩
  rcases ha.2 with hq | hq | hs
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Nat.le_trans hs (Nat.mul_le_mul h (Nat.sub_le_sub_right le _) )))

private theorem monoAlternating (q p a b : Nat) (h : a ≤ b)
    (ha : AlternatingRankBound q p a) : AlternatingRankBound q p b := by
  have le := Nat.mul_le_mul_right (q+4) h
  refine ⟨Nat.le_trans ha.1 le,?_⟩
  rcases ha.2 with hq | hq | hs
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Nat.le_trans hs (Nat.mul_le_mul h (Nat.sub_le_sub_right le _))))

private def indexQ (k : Fin 26) : Nat := 20+2*k.val
private def U (q : Nat) := q*(q+1)/2+1

private theorem exterior_table : ∀ (k : Fin 26) (i : Fin 430),
    ExteriorBound (indexQ k) i.val → i.val ≤ (bounds (indexQ k)).exterior := by
  intro k
  have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl 
  all_goals
    set_option maxRecDepth 5000 in
    set_option maxHeartbeats 0 in decide

private theorem row_data : ∀ k : Fin 26,
    let q := indexQ k
    let b := bounds q
    (2*q+2 ≤ b.exterior) ∧
    (4*(b.exterior-4)*(b.minComp-1) < b.exterior*(q*q+q+1)) ∧
    (b.exterior < 1+b.constantRank+b.alternatingRank+b.zeroRank) ∧
    (6*q+9 < 430) := by decide

private theorem rank_data : ∀ k : Fin 26,
    let q := indexQ k
    let b := bounds q
    let a := b.constantRank-1
    let P := b.minComp
    q+1≤P ∧
    (if q=36 ∨ q=64 then a*q+U q < q*q+q+1
      else a ≤ 2*(P-q-1) ∧ a*(a*q+P-(q*q+q+1)) < (P-q-1)^2) ∧
    ¬ AlternatingRankBound q P (b.alternatingRank-1) ∧
    (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*P := by decide

private theorem growSquare {q a P p : Nat} (hq : q+1≤P) (h : P≤p)
    (large : a ≤ 2*(P-q-1)) (bad : a*(a*q+P-(q*q+q+1)) < (P-q-1)^2) :
    a*(a*q+p-(q*q+q+1)) < (p-q-1)^2 := by
  let t := p-P
  have eq : p=P+t := by unfold t; omega
  have shift : p-q-1=(P-q-1)+t := by omega
  have coeff := Nat.mul_le_mul_right t large
  have bound : a*q+p-(q*q+q+1) ≤ a*q+P-(q*q+q+1)+t := by omega
  have prod := Nat.mul_le_mul_left a bound
  rw [Nat.mul_add] at prod
  have sq : (p-q-1)^2 = (P-q-1)^2 + 2*(P-q-1)*t + t*t := by rw [shift]; grind only
  omega

private theorem rank_table (k : Fin 26) (p : Nat)
    (lo : (bounds (indexQ k)).minComp ≤ p) (hi : p ≤ U (indexQ k)) :
    let q := indexQ k
    let b := bounds q
    ¬ ConstantRankBound q p (b.constantRank-1) ∧
      ¬ AlternatingRankBound q p (b.alternatingRank-1) ∧
      (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*p := by
  let q := indexQ k
  let b := bounds q
  have facts := rank_data k
  change q+1≤b.minComp ∧
    (if q=36 ∨ q=64 then (b.constantRank-1)*q+U q < q*q+q+1
      else b.constantRank-1 ≤ 2*(b.minComp-q-1) ∧
        (b.constantRank-1)*((b.constantRank-1)*q+b.minComp-(q*q+q+1)) < (b.minComp-q-1)^2) ∧
    ¬ AlternatingRankBound q b.minComp (b.alternatingRank-1) ∧
    (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*b.minComp at facts
  change b.minComp≤p at lo
  change p≤U q at hi
  refine ⟨?_,?_,Nat.lt_of_lt_of_le facts.2.2.2 (Nat.mul_le_mul_left 2 lo)⟩
  · intro h
    change ConstantRankBound q p (b.constantRank-1) at h
    have test := facts.2.1
    by_cases hq : q=36 ∨ q=64
    · rw [if_pos hq] at test
      exact Nat.not_le_of_gt test (Nat.le_trans h.1 (Nat.add_le_add_left hi _))
    · rw [if_neg hq] at test
      rcases h.2 with h | h | h
      · exact hq (Or.inl h)
      · exact hq (Or.inr h)
      · exact Nat.not_le_of_gt (growSquare facts.1 lo test.1 test.2) h
  · intro h
    change AlternatingRankBound q p (b.alternatingRank-1) at h
    apply facts.2.2.1
    have n := Nat.mul_le_mul_left 3 lo
    refine ⟨Nat.le_trans n h.1,?_⟩
    rcases h.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Nat.le_trans (Nat.pow_le_pow_left lo 2)
        (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left n _)))))

/-- Every rank tuple in the relevant even degrees 20 through 70 contradicts
the dimension available outside the leave squares. The column-sum inequality
is written after clearing its positive denominator. -/
theorem finite_rank_exclusion (q p s r₀ r₁ r₂ : Nat)
    (lo : 20 ≤ q) (hi : q ≤ 70) (even : q%2=0)
    (size : ExteriorBound q s)
    (column : ∀ t, s ≤ t → t*(q*q+q+1) ≤ 4*(t-4)*p)
    (componentUpper : p ≤ q*(q+1)/2+1)
    (constant : ConstantRankBound q p r₀)
    (alternating : AlternatingRankBound q p r₁)
    (zero : 2*p ≤ r₂*(q+2))
    (parity : q=20 → r₂%2=0)
    (dimension : 1+r₀+r₁+r₂ ≤ s) : False := by
  let k : Fin 26 := ⟨(q-20)/2,by omega⟩
  have kq : indexQ k=q := by change 20+2*((q-20)/2)=q; omega
  have facts := row_data k
  dsimp only at facts
  rw [kq] at facts
  let b := bounds q
  have small : s<430 := Nat.lt_of_le_of_lt size.1 facts.2.2.2
  have bound := exterior_table k ⟨s,small⟩
  rw [kq] at bound
  have cap : s≤b.exterior := bound size
  have lower : b.minComp≤p := by
    by_cases h : b.minComp≤p
    · exact h
    · have hle : p≤b.minComp-1 := by omega
      have bad := Nat.le_trans (column b.exterior cap) (Nat.mul_le_mul_left _ hle)
      exact False.elim (Nat.not_le_of_gt facts.2.1 bad)
  have upper : p≤U q := componentUpper
  have results := rank_table k p
  rw [kq] at results
  have tests := results lower upper
  change ¬ ConstantRankBound q p (b.constantRank-1) ∧
    ¬ AlternatingRankBound q p (b.alternatingRank-1) ∧
    (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*p at tests
  have hc : b.constantRank ≤ r₀ := by
    by_cases h : b.constantRank ≤ r₀
    · exact h
    · exact False.elim (tests.1 (monoConstant q p r₀ _ (by omega) constant))
  have ha : b.alternatingRank ≤ r₁ := by
    by_cases h : b.alternatingRank ≤ r₁
    · exact h
    · exact False.elim (tests.2.1 (monoAlternating q p r₁ _ (by omega) alternating))
  have hz : b.zeroRank ≤ r₂ := by
    by_cases h : b.zeroRank ≤ r₂
    · exact h
    · have le : r₂ ≤ b.zeroRank - (if q=20 then 2 else 1) := by
        split <;> rename_i hq
        · have par := parity hq
          have vr : b.zeroRank=12 := by change (bounds q).zeroRank=12; rw [hq]; rfl
          omega
        · omega
      exact False.elim (Nat.not_le_of_gt tests.2.2
        (Nat.le_trans zero (Nat.mul_le_mul_right _ le)))
  have impossible : b.exterior < 1+b.constantRank+b.alternatingRank+b.zeroRank := facts.2.2.1
  omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.finite_rank_exclusion

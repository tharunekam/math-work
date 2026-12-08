import TwoSquareGaps
import Mathlib.Tactic.NormNum.Prime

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

private def mask : ℕ → ℕ
  | 17 => 1
  | 19 => 7
  | 23 => 1
  | 29 => 4
  | 31 => 7
  | 37 => 1
  | 41 => 6
  | 43 => 0
  | 47 => 0
  | 53 => 1
  | 59 => 2
  | 61 => 2
  | 67 => 1
  | 71 => 4
  | 73 => 0
  | 79 => 2
  | 83 => 0
  | 89 => 4
  | 97 => 0
  | 101 => 3
  | 103 => 1
  | 107 => 0
  | 109 => 4
  | 113 => 0
  | 127 => 0
  | 131 => 6
  | 137 => 0
  | 139 => 4
  | 149 => 5
  | _ => 0

private def DataNumeric (m : ℕ) (k : Fin 8) : Prop := mask m=k.val
private instance (m : ℕ) (k : Fin 8) : Decidable (DataNumeric m k) := by unfold DataNumeric; infer_instance

private def ThreeBits (m : ℕ) : Prop :=
  ((m^2-8).Prime ↔ mask m%2=1) ∧ ((m^2-24).Prime ↔ mask m/2%2=1) ∧ ((m^2-54).Prime ↔ 4≤mask m)

private theorem bits17 : ThreeBits 17 := by norm_num [ThreeBits,mask]
private theorem bits19 : ThreeBits 19 := by norm_num [ThreeBits,mask]
private theorem bits23 : ThreeBits 23 := by norm_num [ThreeBits,mask]
private theorem bits29 : ThreeBits 29 := by norm_num [ThreeBits,mask]
private theorem bits31 : ThreeBits 31 := by norm_num [ThreeBits,mask]
private theorem bits37 : ThreeBits 37 := by norm_num [ThreeBits,mask]
private theorem bits41 : ThreeBits 41 := by norm_num [ThreeBits,mask]
private theorem bits43 : ThreeBits 43 := by norm_num [ThreeBits,mask]
private theorem bits47 : ThreeBits 47 := by norm_num [ThreeBits,mask]
private theorem bits53 : ThreeBits 53 := by norm_num [ThreeBits,mask]
private theorem bits59 : ThreeBits 59 := by norm_num [ThreeBits,mask]
private theorem bits61 : ThreeBits 61 := by norm_num [ThreeBits,mask]
private theorem bits67 : ThreeBits 67 := by norm_num [ThreeBits,mask]
private theorem bits71 : ThreeBits 71 := by norm_num [ThreeBits,mask]
private theorem bits73 : ThreeBits 73 := by norm_num [ThreeBits,mask]
private theorem bits79 : ThreeBits 79 := by norm_num [ThreeBits,mask]
private theorem bits83 : ThreeBits 83 := by norm_num [ThreeBits,mask]
private theorem bits89 : ThreeBits 89 := by norm_num [ThreeBits,mask]
private theorem bits97 : ThreeBits 97 := by norm_num [ThreeBits,mask]
private theorem bits101 : ThreeBits 101 := by norm_num [ThreeBits,mask]
private theorem bits103 : ThreeBits 103 := by norm_num [ThreeBits,mask]
private theorem bits107 : ThreeBits 107 := by norm_num [ThreeBits,mask]
private theorem bits109 : ThreeBits 109 := by norm_num [ThreeBits,mask]
private theorem bits113 : ThreeBits 113 := by norm_num [ThreeBits,mask]
private theorem bits127 : ThreeBits 127 := by norm_num [ThreeBits,mask]
private theorem bits131 : ThreeBits 131 := by norm_num [ThreeBits,mask]
private theorem bits137 : ThreeBits 137 := by norm_num [ThreeBits,mask]
private theorem bits139 : ThreeBits 139 := by norm_num [ThreeBits,mask]
private theorem bits149 : ThreeBits 149 := by norm_num [ThreeBits,mask]

private def primeRoots : List ℕ := [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149]
private theorem root_members : ∀ m : Fin 150, 17≤m.val → m.val.Prime → m.val∈primeRoots := by decide +kernel

private theorem tabulated {m : ℕ} (lo : 17≤m) (hi : m<150) (pr : m.Prime) : ThreeBits m := by
  have mem := root_members ⟨m,hi⟩ lo pr
  change m ∈ primeRoots at mem
  simp only [primeRoots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bits17
  · exact bits19
  · exact bits23
  · exact bits29
  · exact bits31
  · exact bits37
  · exact bits41
  · exact bits43
  · exact bits47
  · exact bits53
  · exact bits59
  · exact bits61
  · exact bits67
  · exact bits71
  · exact bits73
  · exact bits79
  · exact bits83
  · exact bits89
  · exact bits97
  · exact bits101
  · exact bits103
  · exact bits107
  · exact bits109
  · exact bits113
  · exact bits127
  · exact bits131
  · exact bits137
  · exact bits139
  · exact bits149

private theorem numeric_table {m : ℕ} (lo : 17≤m) (hi : m<150) (pr : m.Prime) (k : Fin 8) :
    Numeric m k ↔ DataNumeric m k := by
  obtain ⟨one,two,three⟩ := tabulated lo hi pr
  have cap : ∀ n : Fin 150, mask n.val<8 := by decide +kernel
  have bd : mask m<8 := cap ⟨m,hi⟩
  have bk := k.isLt
  unfold Numeric DataNumeric
  rw [one,two,three]
  omega

theorem eight_exact_minima (k : Fin 8) :
    Nat.Prime (first k) ∧ Profile (first k) k ∧
    ∀ m : ℕ, 17 ≤ m → m < first k → m.Prime → ¬Profile m k := by
  have positive : ∀ j : Fin 8, Nat.Prime (first j) ∧ Odd (first j) ∧
      54 ≤ (first j)^2 ∧ first j ≤ 149 ∧ DataNumeric (first j) j := by decide +kernel
  have negative : ∀ j : Fin 8, ∀ m : Fin 150, 17 ≤ m.val → m.val < first j → m.val.Prime →
      Odd m.val ∧ ¬DataNumeric m.val j := by decide +kernel
  obtain ⟨pr,odd,cap,small,code⟩ := positive k
  have seed : ∀ j : Fin 8, 17≤first j := by decide +kernel
  refine ⟨pr,(profile_iff_numeric odd cap k).mpr ((numeric_table (seed k) (by omega) pr k).mpr code),?_⟩
  intro m lo hi prime facts
  have v : Odd m ∧ ¬DataNumeric m k := negative k ⟨m,by omega⟩ lo hi prime
  have bound : 17^2≤m^2 := Nat.pow_le_pow_left lo 2
  have capm : 54≤m^2 := by omega
  exact v.2 ((numeric_table lo (by omega) prime k).mp ((profile_iff_numeric v.1 capm k).mp facts))

#print axioms profile_iff_numeric
#print axioms eight_exact_minima
end A154258.TwoSquareGaps

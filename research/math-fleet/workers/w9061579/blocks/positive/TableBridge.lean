prelude
import Init.Data.Nat.Basic
import BareConsecutive

namespace A087597.TableBridge
open A087597.BarePrefix

private theorem bandLeft : (x y : Bool) → Eq (Bool.and x y) true → Eq x true
  | false, _, h => nomatch h
  | true, _, _ => rfl

private theorem bandRight : (x y : Bool) → Eq (Bool.and x y) true → Eq y true
  | false, _, h => nomatch h
  | true, _, h => h

private theorem orRight (x : Bool) : Bool.or x true = true := by cases x <;> rfl

theorem hasIndexBelow_of_index {bound i z : Nat} (hi : i < bound) (hv : triangle i = z) :
    hasIndexBelow bound z = true := by
  have he : Nat.beq (triangle i) z = true := by rw [hv]; exact Nat.beq_refl z
  exact @Nat.le.rec (Nat.succ i) (fun m _ => hasIndexBelow m z = true)
    (Eq.trans (congrArg (Bool.or (hasIndexBelow i z)) he) (orRight _))
    (fun {m} _ ih => congrArg (fun v => Bool.or v (Nat.beq (triangle m) z)) ih)
    bound hi

private theorem extractRow (s : Nat) {j n : Nat} (hj : j < n) :
    range s n = true → row (s+j) = true :=
  @Nat.le.rec (Nat.succ j) (fun m _ => range s m = true → row (s+j) = true)
    (bandRight (range s j) (row (s+j)))
    (fun {_} _ ih h => ih (bandLeft _ _ h)) n hj

private theorem selectRow {s n k : Nat} (lo : s ≤ k) (hi : k < s+n)
    (cert : range s n = true) : row k = true := by
  cases Nat.le.dest lo with
  | intro j he =>
    cases he
    cases Nat.lt_or_ge j n with
    | inl hj => exact extractRow s hj cert
    | inr hj => exact False.elim ((Nat.not_lt_of_ge (Nat.add_le_add_left hj s)) hi)

private theorem everyRow {k : Nat} (hk : k < 166) : row k = true :=
  if h10 : k < 10 then selectRow (Nat.zero_le k) h10 indices_0_9
  else if h20 : k < 20 then selectRow (Nat.le_of_not_lt h10) h20 indices_10_19
  else if h30 : k < 30 then selectRow (Nat.le_of_not_lt h20) h30 indices_20_29
  else if h40 : k < 40 then selectRow (Nat.le_of_not_lt h30) h40 indices_30_39
  else if h50 : k < 50 then selectRow (Nat.le_of_not_lt h40) h50 indices_40_49
  else if h60 : k < 60 then selectRow (Nat.le_of_not_lt h50) h60 indices_50_59
  else if h70 : k < 70 then selectRow (Nat.le_of_not_lt h60) h70 indices_60_69
  else if h80 : k < 80 then selectRow (Nat.le_of_not_lt h70) h80 indices_70_79
  else if h90 : k < 90 then selectRow (Nat.le_of_not_lt h80) h90 indices_80_89
  else if h100 : k < 100 then selectRow (Nat.le_of_not_lt h90) h100 indices_90_99
  else if h110 : k < 110 then selectRow (Nat.le_of_not_lt h100) h110 indices_100_109
  else if h120 : k < 120 then selectRow (Nat.le_of_not_lt h110) h120 indices_110_119
  else if h130 : k < 130 then selectRow (Nat.le_of_not_lt h120) h130 indices_120_129
  else if h140 : k < 140 then selectRow (Nat.le_of_not_lt h130) h140 indices_130_139
  else if h150 : k < 150 then selectRow (Nat.le_of_not_lt h140) h150 indices_140_149
  else if h160 : k < 160 then selectRow (Nat.le_of_not_lt h150) h160 indices_150_159
  else selectRow (Nat.le_of_not_lt h160) hk indices_160_165

private theorem trueOr : (x y : Bool) → Bool.or x y = true → x = true ∨ y = true
  | false, _, h => Or.inr h
  | true, _, _ => Or.inl rfl

theorem candidates_of_row {k : Nat} (hk : k < 166) (h : isThreePrefixEnd k = true) :
    triangle k = 105 ∨ triangle k = 153 ∨ triangle k = 666 := by
  have hr := everyRow hk
  unfold row at hr
  rw [h] at hr
  change expected k = true at hr
  cases trueOr _ _ hr with
  | inl h1 => exact Or.inl (Nat.eq_of_beq_eq_true h1)
  | inr h2 =>
    cases trueOr _ _ h2 with
    | inl h3 => exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h3))
    | inr h4 => exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true h4))

private noncomputable def scan (fuel : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ prev z =>
    @Bool.rec (fun _ => Nat) 0
      (10 * prev (z/10) + gap ((z/10)%10) (z%10)) (Nat.ble 10 z)) fuel

/-- Decimal differences are formed from the most significant end. Each
recursive step divides by ten so z steps suffice for every positive z. -/
noncomputable def decimalImage (z : Nat) : Nat := scan z z

def Tri (z : Nat) : Prop := Exists (fun k : Nat => triangle k = z)
def Term (z : Nat) : Prop := Tri z ∧ Tri (decimalImage z)

theorem image153 : decimalImage 153 = 42 := rfl

theorem chain105 : Term 1 ∧ Term 10 ∧ Term 105 :=
  ⟨⟨⟨1,rfl⟩,⟨0,rfl⟩⟩,⟨⟨4,rfl⟩,⟨1,rfl⟩⟩,⟨⟨14,rfl⟩,⟨5,rfl⟩⟩⟩
theorem chain666 : Term 6 ∧ Term 66 ∧ Term 666 :=
  ⟨⟨⟨3,rfl⟩,⟨0,rfl⟩⟩,⟨⟨11,rfl⟩,⟨0,rfl⟩⟩,⟨⟨36,rfl⟩,⟨0,rfl⟩⟩⟩

#print axioms hasIndexBelow_of_index
#print axioms candidates_of_row
#print axioms image153
#print axioms chain105
#print axioms chain666
end A087597.TableBridge

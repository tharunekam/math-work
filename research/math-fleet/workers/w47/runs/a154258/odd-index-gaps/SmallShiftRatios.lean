import RatioClassification

namespace A154258.SmallShiftRatios

open Nat A154258.OddIndexGaps A154258.RatioClassification

def values : List ℕ := [2,3,4,5,6,7,9,10,11,12,14,17,22,25,26,27,28,30,33,35,38,43,46,56,59,64,65,67,69,77,80,85,90,93,98,114,119,145]

/- The finite calculation uses independent bounded index variables and
the exact Fibonacci parity from the definition of IsShift. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_forward : ∀ (s : Fin 13) (t : Fin 7),
    2 ≤ s.val → 2 ≤ t.val → (fib s.val%2=1 ∨ fib t.val%2=1) →
    fib s.val+fib t.val^2 ≤ 145 → fib s.val+fib t.val^2 ∈ values := by decide

theorem of_member (v : ℕ) (h : v ∈ values) : IsShift v := by
  simp only [values,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨4,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨2,3,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨4,3,by decide,by decide,by decide,by decide⟩
  · exact ⟨6,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨2,4,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,4,by decide,by decide,by decide,by decide⟩
  · exact ⟨4,4,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,3,by decide,by decide,by decide,by decide⟩
  · exact ⟨8,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨8,3,by decide,by decide,by decide,by decide⟩
  · exact ⟨2,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨4,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨8,4,by decide,by decide,by decide,by decide⟩
  · exact ⟨6,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,4,by decide,by decide,by decide,by decide⟩
  · exact ⟨8,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨10,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨10,3,by decide,by decide,by decide,by decide⟩
  · exact ⟨10,4,by decide,by decide,by decide,by decide⟩
  · exact ⟨2,6,by decide,by decide,by decide,by decide⟩
  · exact ⟨4,6,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,6,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,6,by decide,by decide,by decide,by decide⟩
  · exact ⟨10,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨8,6,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,2,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,3,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,4,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨10,6,by decide,by decide,by decide,by decide⟩
  · exact ⟨12,2,by decide,by decide,by decide,by decide⟩

theorem to_member {z : ℕ} (hz : z ≤ 145) (h : IsShift z) : z ∈ values := by
  obtain ⟨s,t,hs,ht,hp,rfl⟩ := h
  have ns : s < 13 := by
    by_contra bad
    have h₁ := fib_mono (show 13 ≤ s by omega)
    have h₂ : fib 13=233 := by decide
    omega
  have nt : t < 7 := by
    by_contra bad
    have h₁ := fib_mono (show 7 ≤ t by omega)
    have h₂ : fib 7=13 := by decide
    have h₃ := Nat.mul_le_mul h₁ h₁
    simp only [h₂] at h₃
    rw [pow_two] at hz
    omega
  exact finite_forward ⟨s,ns⟩ ⟨t,nt⟩ hs ht hp hz

def Exception (a b : ℕ) : Prop :=
  (a=2 ∧ b=3) ∨ (a=3 ∧ b=4) ∨ (a=4 ∧ b=5) ∨
  (a=5 ∧ b=6) ∨ (a=14 ∧ b=17)

private def FiniteEven (a b : ℕ) : Prop :=
  (a=7 ∧ b=9) ∨ (a=17 ∧ b=22) ∨ (a=46 ∧ b=56) ∨ (a=119 ∧ b=145)

private instance (a b : ℕ) : Decidable (Exception a b) := by
  unfold Exception
  infer_instance

private instance (a b : ℕ) : Decidable (FiniteEven a b) := by
  unfold FiniteEven
  infer_instance

private def checkPair (a b : ℕ) : Bool :=
  if a < b ∧ 7*a < 6*b ∧
      values.all (fun z => decide (z ≤ a ∨ b ≤ z)) = true then
    decide (Exception a b ∨ FiniteEven a b)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allPairs :
    values.all (fun a => values.all (fun b => checkPair a b)) = true := by decide

private theorem allSmall : values.all (fun z => decide (z < 146)) = true := by decide

private theorem table : ∀ (a b : Fin 146),
    a.val ∈ values → b.val ∈ values → a.val < b.val → 7*a.val < 6*b.val →
    (∀ z : Fin 146, z.val ∈ values → z.val ≤ a.val ∨ b.val ≤ z.val) →
    Exception a.val b.val ∨ FiniteEven a.val b.val := by
  intro a b ha hb lt ratio adjacent
  have row := List.all_eq_true.mp allPairs a.val ha
  have pair := List.all_eq_true.mp row b.val hb
  have middle : values.all (fun z => decide (z ≤ a.val ∨ b.val ≤ z)) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    have small : z < 146 := of_decide_eq_true (List.all_eq_true.mp allSmall z hz)
    exact decide_eq_true (adjacent ⟨z,small⟩ hz)
  apply of_decide_eq_true
  have condition : a.val < b.val ∧ 7*a.val < 6*b.val ∧
      values.all (fun z => decide (z ≤ a.val ∨ b.val ≤ z)) = true := ⟨lt,ratio,middle⟩
  simpa only [checkPair,if_pos condition] using pair

private theorem true_even {a b : ℕ} (h : FiniteEven a b) : EvenGap a b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨1,by decide,by decide,by decide⟩
  · exact ⟨2,by decide,by decide,by decide⟩
  · exact ⟨3,by decide,by decide,by decide⟩
  · exact ⟨4,by decide,by decide,by decide⟩

theorem classify {a b : ℕ} (h : Next a b) :
    7*a < 6*b ↔ EvenGap a b ∨ Exception a b := by
  constructor
  · intro hr
    by_cases hl : 145 ≤ a
    · exact Or.inl (classify_large h hl hr)
    · have h145 : IsShift 145 := of_member 145 (by decide)
      have hu : b ≤ 145 := (h.2.2.2 _ h145).resolve_left (by omega)
      have certified := table ⟨a,by omega⟩ ⟨b,by omega⟩
        (to_member (by omega) h.1) (to_member hu h.2.1) h.2.2.1 hr
        (fun z hz => h.2.2.2 z.val (of_member _ hz))
      exact certified.elim Or.inr (fun e => Or.inl (true_even e))
  · rintro (e | e)
    · exact even_gap_ratio e
    · rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

#print axioms finite_forward
#print axioms table
#print axioms classify

end A154258.SmallShiftRatios

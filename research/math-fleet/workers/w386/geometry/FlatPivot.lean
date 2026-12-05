import Init
namespace W386Pivot
def cut (b l : Nat) := (2^b-1) ^^^ (1 <<< l)
def opposite (l : Nat) := if l % 2 = 0 then l+1 else l-1
def holds (b : Nat) (p : Nat → Prop) (w : Nat) := ∃ l, l<b ∧ w.testBit l=true ∧ p l
def merge (b acc incoming l : Nat) := (acc &&& cut b (opposite l)) ||| (incoming &&& cut b l)
theorem kept {b i j : Nat} (h : i < b) (d : j≠i) : (cut b j).testBit i=true := by
  simp [cut,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.one_shiftLeft,h,d]
theorem merge_sound {b : Nat} {p : Nat → Prop} (hop : ∀ i, p i → ¬ p (opposite i))
    {a c : Nat} (ha : holds b p a) (hc : holds b p c) (l : Nat) : holds b p (merge b a c l) := by
  by_cases h : p l
  · obtain ⟨i,hi,bit,yes⟩ := ha
    have d : opposite l≠i := fun e => hop l h (e ▸ yes)
    exact ⟨i,hi,by simp [merge,Nat.testBit_or,Nat.testBit_and,bit,kept hi d],yes⟩
  · obtain ⟨i,hi,bit,yes⟩ := hc
    have d : l≠i := fun e => h (e ▸ yes)
    exact ⟨i,hi,by simp [merge,Nat.testBit_or,Nat.testBit_and,bit,kept hi d],yes⟩
def walk (b : Nat) (db : Nat → Nat) : Nat → List Nat → Nat → Nat
  | _, [], a => a
  | w, j::js, a => walk b db (w >>> 12) js (merge b a (db j) (w &&& 4095))
theorem walk_sound {b : Nat} {p : Nat → Prop} (hop : ∀ i, p i → ¬ p (opposite i))
    (db : Nat → Nat) (js : List Nat) (prev : ∀ i ∈ js, holds b p (db i)) (w a : Nat)
    (ha : holds b p a) : holds b p (walk b db w js a) := by
  induction js generalizing w a with
  | nil => exact ha
  | cons j tail ih => exact ih (fun i h => prev i (by simp [h])) _ _ (merge_sound hop ha (prev j (by simp)) _)
end W386Pivot
#print axioms W386Pivot.walk_sound


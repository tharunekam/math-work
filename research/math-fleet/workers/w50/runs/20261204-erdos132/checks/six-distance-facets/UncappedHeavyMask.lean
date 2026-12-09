module
prelude
public import UncappedHeavyCover
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.List.Count
public import Init.Data.List.Nat.Range
public import Init.Omega
@[expose] public section
set_option maxHeartbeats 0
namespace Erdos132.UncappedHeavyCover

def hueMask (f : Nat→Fin 5) (h : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => (if (f 0).val=h then 1 else 0) + 2*hueMask (fun i=>f (i+1)) h n

theorem mask_lt (f : Nat→Fin 5) (h n : Nat) : hueMask f h n < 2^n := by
  induction n generalizing f with
  | zero => simp [hueMask]
  | succ n ih =>
    have tail:=ih (fun i=>f (i+1))
    rw [hueMask,Nat.pow_succ]
    split <;> omega

theorem mask_bits (f : Nat→Fin 5) (h n i : Nat) (hi : i<n) :
    (hueMask f h n).testBit i=decide ((f i).val=h) := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [hueMask,Nat.testBit_zero]
      rcases Decidable.em ((f 0).val=h) with eq|eq
      · rw [if_pos eq,decide_eq_true eq]
        apply decide_eq_true
        omega
      · rw [if_neg eq,decide_eq_false eq]
        apply decide_eq_false
        omega
    | succ i =>
      rw [hueMask,Nat.testBit_succ]
      have next:=ih (fun j=>f (j+1)) i (by omega)
      have eq : ((if (f 0).val=h then 1 else 0)+2*hueMask (fun j=>f (j+1)) h n)/2=
          hueMask (fun j=>f (j+1)) h n := by split <;> omega
      rw [eq]
      exact next

def population (f : Nat→Fin 5) (h : Nat) :=
  ((List.range 7).filter (fun i=>decide ((f i).val=h))).length
def weight (mask : Nat) := ((List.range 7).filter (fun i=>mask.testBit i)).length

theorem mask_weight (f : Nat→Fin 5) (h : Nat) : weight (hueMask f h 7)=population f h := by
  unfold weight population
  have eq : ∀i∈List.range 7,(hueMask f h 7).testBit i=decide ((f i).val=h) :=
    fun i hi=>mask_bits f h 7 i (List.mem_range.mp hi)
  rw [List.filter_congr eq]

theorem initial_fits (f : Nat→Fin 5) (h : Nat) (small : h<5) :
    Fits h (initial h (hueMask f h 7)) f := by
  intro i hi
  rw [initial,mask_bits f h 7 i hi]
  rcases Decidable.em ((f i).val=h) with eq|eq
  · simp [eq,show h≠5 by omega]
  · simp [eq]

/-- Physical spokes around this root have been registered as one of the exceptional raw words. -/
theorem register_heavy (book : Nat→Option Cylinder) (allowed base : List Nat)
    (f : Nat→Fin 5) (h : Nat) (small : h<5) (heavy : 14≤base.count h+population f h)
    (covered : ∀ m, m<128 → 14≤base.count h+weight m →
      ∃ t, check book allowed h (initial h m) t=true)
    (forbidden : ∀ id r, book id=some r → ¬r.matches f) : ∃ raw∈allowed, Exact f raw := by
  have bound : hueMask f h 7<128 := by simpa using mask_lt f h 7
  obtain ⟨t,pass⟩:=covered _ bound (by simpa [mask_weight] using heavy)
  exact physical book allowed h small t _ f (initial_fits f h small) pass forbidden
end Erdos132.UncappedHeavyCover
#print axioms Erdos132.UncappedHeavyCover.register_heavy
end

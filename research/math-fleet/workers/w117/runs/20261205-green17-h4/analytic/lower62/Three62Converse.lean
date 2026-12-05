import Three62

/-! Each of the six necessary width-62 transversals actually hits every length-17 progression. -/
namespace Green17Three62
open Green17Prefix204

def tripleColor (a i : Nat) : Bool := decide (i=a ∨ i=a+17 ∨ i=a+34)

def allCovered (t : Nat) : Bool := (List.range 3).all fun j =>
  (List.range (62-16*(j+1))).all fun s =>
    (List.range 17).any fun k => tripleColor t (s+k*(j+1))

theorem sixTables : (List.range 6).all (fun j => allCovered (11+j))=true := by decide +kernel

theorem sixCounts :
    (List.range 6).all (fun j => decide (count (tripleColor (11+j)) 0 62=3))=true := by decide +kernel

theorem realizes (t : Nat) (lo : 11≤t) (hi : t<17) :
    Hit (tripleColor t) 62 ∧ count (tripleColor t) 0 62=3 := by
  have mem := List.mem_range.mpr (show t-11<6 by omega)
  have cases := List.all_eq_true.mp sixTables (t-11) mem
  have population := of_decide_eq_true (List.all_eq_true.mp sixCounts (t-11) mem)
  rw [show 11+(t-11)=t by omega] at cases population
  refine ⟨?_,population⟩
  intro s d pos fit
  have row := List.all_eq_true.mp cases (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at row
  have yes := List.all_eq_true.mp row s (List.mem_range.mpr (by omega))
  obtain ⟨k,hk,red⟩ := List.any_eq_true.mp yes
  exact ⟨k,List.mem_range.mp hk,red⟩

theorem same_count (f g : Nat → Bool) (n : Nat) (same : ∀ i : Nat, i<n → f i=g i) :
    count f 0 n=count g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pref := ih (fun i hi => same i (by omega))
    simp only [count,Nat.zero_add,pref,same n (by omega)]

theorem exact_transversals (f : Nat → Bool) : Hit f 62 ∧ count f 0 62≤3 ↔
    ∃ a : Nat, 11≤a ∧ a<17 ∧ ∀ i : Nat, i<62 → (f i=true ↔ i=a ∨ i=a+17 ∨ i=a+34) := by
  constructor
  · intro h
    exact shape f h.1 h.2
  · rintro ⟨a,lo,hi,occupied⟩
    obtain ⟨hits,size⟩ := realizes a lo hi
    have same (i : Nat) (lt : i<62) : f i=tripleColor a i := by
      have agree : f i=true ↔ tripleColor a i=true := by
        simpa only [tripleColor,decide_eq_true_eq] using occupied i lt
      cases e : f i <;> cases e' : tripleColor a i <;> simp_all
    refine ⟨?_,?_⟩
    · intro s d dp lim
      obtain ⟨k,lt,red⟩ := hits s d dp lim
      have le := Nat.mul_le_mul_right d (show k≤16 by omega)
      exact ⟨k,lt,by rw [same _ (by omega)]; exact red⟩
    · rw [same_count f (tripleColor a) 62 same,size]
      decide

#print axioms realizes
#print axioms exact_transversals
end Green17Three62

import SevenColumns

namespace E19Seven

def sixBits (a b c d e f : Bool) : Nat :=
  (if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+
  (if d then 8 else 0)+(if e then 16 else 0)+(if f then 32 else 0)

private theorem six_bound : ∀ a b c d e f : Bool,sixBits a b c d e f<64 := by decide +kernel

private theorem six_test : ∀ a b c d e f : Bool,∀ i : Fin 6,
    (sixBits a b c d e f).testBit i.val=([a,b,c,d,e,f][i.val]!) := by decide +kernel

def signature (inc : Nat → Nat → Bool) (p : Nat) :=
  sixBits (inc 0 p) (inc 1 p) (inc 2 p) (inc 3 p) (inc 4 p) (inc 5 p)

theorem signature_range (inc : Nat → Nat → Bool) (p : Nat) : signature inc p<64 :=
  six_bound _ _ _ _ _ _

theorem signature_bit (inc : Nat → Nat → Bool) (p i : Nat) (hi : i<6) :
    (signature inc p).testBit i=inc i p := by
  rw [signature,six_test _ _ _ _ _ _ ⟨i,hi⟩]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with h|h|h|h|h|h <;> subst i <;> rfl

private theorem pair_bounds : ∀ j : Fin 15,
    (linePairs[j.val]!).1<(linePairs[j.val]!).2 ∧ (linePairs[j.val]!).2<6 := by decide +kernel

theorem signature_pair (inc : Nat → Nat → Bool) (p q : Nat) (bound : q<15) :
    q∈pairCells (signature inc p) ↔
    inc (linePairs[q]!).1 p=true ∧ inc (linePairs[q]!).2 p=true := by
  obtain ⟨lt,hi⟩ := pair_bounds ⟨q,bound⟩
  rw [table_cells_geometric ⟨_,signature_range inc p⟩]
  change q∈(List.range 15).filter (fun j =>
    (signature inc p).testBit (linePairs[j]!).1 && (signature inc p).testBit (linePairs[j]!).2) ↔ _
  simp only [List.mem_filter,List.mem_range,bound,true_and,Bool.and_eq_true]
  rw [signature_bit inc p _ (Nat.lt_trans lt hi),signature_bit inc p _ hi]

/-- For incidence given directly by geometric line membership, the
six-clique hypotheses imply that the column exact-cover algorithm visits
the geometry, independently of how the thirteen points were named. -/
theorem geometric_six_clique (points : List Nat) (inc : Nat → Nat → Bool)
    (card : points.length≤13)
    (meet : ∀ i j : Nat, i<j → j<6 → ∃ p∈points, inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat, i<j → j<6 → ∀ x∈points, ∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y) :
    ∃ core∈cores, core.Perm (intersectionTypes points (signature inc)) := by
  apply six_clique_capture points _ card (fun p _ => signature_range inc p)
  · intro q hq
    have bound := List.mem_range.mp hq
    obtain ⟨lt,hi⟩ := pair_bounds ⟨q,bound⟩
    obtain ⟨p,hp,hit⟩ := meet _ _ lt hi
    exact ⟨p,hp,(signature_pair _ _ _ bound).mpr hit⟩
  · intro x hx y hy q hqx hqy
    have bound := List.mem_range.mp (geometric_pair_range (signature_range inc x) hqx)
    obtain ⟨lt,hi⟩ := pair_bounds ⟨q,bound⟩
    obtain ⟨ix,jx⟩ := (signature_pair _ _ _ bound).mp hqx
    obtain ⟨iy,jy⟩ := (signature_pair _ _ _ bound).mp hqy
    exact linear _ _ lt hi x hx y hy ix jx iy jy

end E19Seven
#print axioms E19Seven.geometric_six_clique

import Init

namespace WindowCertificate

def HasTuple (n m L : Nat) : Prop :=
  ∃ a : Fin n → Nat, Function.Injective a ∧
    ∀ i, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i

private theorem length_le_of_injective_rows {I : Type} (rep : I → Nat)
    (inj : Function.Injective rep) (rows : List I) (slots : List Nat)
    (unique : rows.Nodup) (lands : ∀ i ∈ rows, rep i ∈ slots) :
    rows.length ≤ slots.length := by
  have mapped : (rows.map rep).Nodup := by
    change (rows.map rep).Pairwise (fun x y => x ≠ y)
    rw [List.pairwise_map]
    exact unique.imp (fun h eq => h (inj eq))
  have contained : rows.map rep ⊆ slots := by
    intro v hv
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hv
    exact eq ▸ lands i hi
  simpa only [List.length_map] using mapped.length_le_of_subset contained

/-- A certificate needs only distinct rows. Duplicate offsets on the right
are allowed, because they can only increase the bound on their count. -/
theorem noTupleOfCertificate {n m L : Nat} (rows : List (Fin n)) (slots : List Nat)
    (unique : rows.Nodup) (small : slots.length < rows.length)
    (cover : ∀ i ∈ rows, ∀ j : Fin L, 0 < j.val →
      (i.val + 1) ∣ m + j.val → j.val ∈ slots) :
    ¬ HasTuple n m L := by
  rintro ⟨a, inj, ok⟩
  let rep (i : Fin n) := a i - m
  have recover (i : Fin n) : m + rep i = a i := by
    have h := (ok i).1
    change m + (a i - m) = a i
    omega
  have rinj : Function.Injective rep := by
    intro i j eq
    exact inj ((recover i).symm.trans ((congrArg (fun x => m + x) eq).trans (recover j)))
  have lands (i : Fin n) (hi : i ∈ rows) : rep i ∈ slots := by
    obtain ⟨lo, up, dvd⟩ := ok i
    have recombine := recover i
    have positive : 0 < rep i := by omega
    have below : rep i < L := by omega
    exact cover i hi ⟨rep i,below⟩ positive (recombine.symm ▸ dvd)
  exact (Nat.not_lt_of_ge (length_le_of_injective_rows rep rinj rows slots unique lands)) small

end WindowCertificate

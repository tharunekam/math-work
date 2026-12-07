prelude
import TightPhases
import Init.Data.List.Erase

namespace ExtremalRepacking

private theorem drop_owners (owners rows : List Nat) (nd : rows.Nodup) :
    ∃ kept : List Nat, kept.Nodup ∧ (∀ p ∈ kept, p ∈ rows) ∧
      (∀ p ∈ owners, p ∉ kept) ∧ rows.length ≤ kept.length + owners.length := by
  induction owners generalizing rows with
  | nil => exact ⟨rows,nd,fun _ h => h,fun _ h => False.elim (List.not_mem_nil h),by simp⟩
  | cons q qs ih =>
    obtain ⟨kept,nod,sub,outside,budget⟩ := ih (rows.erase q) (List.Nodup.erase q nd)
    have one : rows.length ≤ (rows.erase q).length + 1 := by
      by_cases mem : q ∈ rows
      · rw [List.length_erase_of_mem mem]; omega
      · simp [List.erase_of_not_mem mem]
    refine ⟨kept,nod,fun p hp => ((List.Nodup.mem_erase_iff nd).mp (sub p hp)).2,?_,?_⟩
    · intro p mem
      cases List.mem_cons.mp mem with
      | inl eq =>
        intro inside
        exact ((List.Nodup.mem_erase_iff nd).mp (sub p inside)).1 eq
      | inr rest => exact outside p rest
    · simp only [List.length_cons]; omega

/-- A residual partition with a designated site per row and k additional owned sites
    contains a tight family of at least rows.length−k rows. All untouched classes are preserved. -/
theorem extract_tight {A : Nat → Prop} {H : Nat} (old anchor : Nat → Nat)
    (rows : List Nat) (extras : List (Nat × Nat))
    (nd : rows.Nodup) (usable : ∀ p ∈ rows, A p)
    (owned : ∀ p ∈ rows, anchor p % p = old p % p)
    (extraOwned : ∀ e ∈ extras, e.1 ∈ rows ∧ e.2 % e.1 = old e.1 % e.1)
    (partition : ∀ n, 1 ≤ n → n ≤ H → FixedHit A old rows n ∨
      (∃ p ∈ rows, n = anchor p) ∨ ∃ e ∈ extras, n = e.2) :
    ∃ t, ∃ T : TightFamily A H t, rows.length ≤ t + extras.length ∧
      (∀ i, T.row i ∈ rows ∧ T.site i = anchor (T.row i)) ∧ T.old = old := by
  obtain ⟨kept,nod,sub,excludedRows,card⟩ := drop_owners (extras.map Prod.fst) rows nd
  let label (i : Fin kept.length) := kept[i.val]
  have in_kept (i : Fin kept.length) : label i ∈ kept := List.getElem_mem i.isLt
  have outsideIndices {p : Nat} (h : p ∉ kept) : ∀ i, label i ≠ p :=
    fun i eq => h (eq ▸ in_kept i)
  refine ⟨kept.length, ?_⟩
  refine ⟨⟨label, (fun i => anchor (label i)), old,
    (fun i j eq => Fin.ext ((List.getElem_inj nod).mp eq)),
    (fun i => usable _ (sub _ (in_kept i))), ?_⟩, ?_, ?_, rfl⟩
  · intro n lo hi
    cases partition n lo hi with
    | inl fixed =>
      obtain ⟨p,valid,out,hit⟩ := fixed
      exact Or.inl ⟨p,valid,outsideIndices (fun mem => out (sub p mem)),hit⟩
    | inr listed =>
      cases listed with
      | inl own =>
        obtain ⟨p,mem,eq⟩ := own
        by_cases keep : p ∈ kept
        · obtain ⟨i,lt,at_i⟩ := List.mem_iff_getElem.mp keep
          exact Or.inr ⟨⟨i,lt⟩,eq.trans (congrArg anchor at_i.symm)⟩
        · exact Or.inl ⟨p,usable p mem,outsideIndices keep,eq ▸ owned p mem⟩
      | inr extra =>
        obtain ⟨e,mem,eq⟩ := extra
        obtain ⟨good,hit⟩ := extraOwned e mem
        have not_in := excludedRows e.1 (List.mem_map.mpr ⟨e,mem,rfl⟩)
        exact Or.inl ⟨e.1,usable _ good,outsideIndices not_in,eq ▸ hit⟩
  · simpa only [List.length_map] using card
  · exact fun i => ⟨sub _ (in_kept i),rfl⟩

end ExtremalRepacking
#print axioms ExtremalRepacking.extract_tight

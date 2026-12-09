import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Lemmas

namespace E19Select

/-- An incidence signature and the chosen representative point. -/
abbrev Site := Nat × Nat

def disjointFrom (used : Nat) : List Site → Prop
  | [] => True
  | a :: rest => a.1 &&& used = 0 ∧ disjointFrom (a.1 ||| used) rest

def select (used : Nat) : List Site → List (List Site)
  | [] => [[]]
  | a :: rest =>
    select used rest ++
      (if a.1 &&& used = 0 then (select (a.1 ||| used) rest).map (a :: ·) else [])

/-- The bit-mask pruning visits precisely the order-preserving selections that
meet each previously present line in at most one representative. -/
theorem select_spec (available chosen : List Site) (used : Nat) :
    chosen ∈ select used available ↔ chosen.Sublist available ∧ disjointFrom used chosen := by
  induction available generalizing chosen used with
  | nil =>
    cases chosen <;> simp [select,disjointFrom]
  | cons a rest ih =>
    rw [select,List.mem_append,List.sublist_cons_iff]
    by_cases free : a.1 &&& used = 0
    · rw [if_pos free,List.mem_map]
      constructor
      · rintro (old | ⟨s,hs,rfl⟩)
        · obtain ⟨sub,h⟩ := (ih _ _).mp old
          exact ⟨Or.inl sub,h⟩
        · obtain ⟨sub,h⟩ := (ih _ _).mp hs
          exact ⟨Or.inr ⟨s,rfl,sub⟩,free,h⟩
      · rintro ⟨old | ⟨s,rfl,sub⟩,h⟩
        · exact Or.inl ((ih _ _).mpr ⟨old,h⟩)
        · exact Or.inr ⟨s,(ih _ _).mpr ⟨sub,h.2⟩,rfl⟩
    · rw [if_neg free]
      simp only [List.not_mem_nil,or_false]
      constructor
      · intro h
        obtain ⟨sub,h⟩ := (ih _ _).mp h
        exact ⟨Or.inl sub,h⟩
      · rintro ⟨sub | ⟨s,rfl,_⟩,h⟩
        · exact (ih _ _).mpr ⟨sub,h⟩
        · exact False.elim (free h.1)

def oldMask (chosen : List Site) : Nat := chosen.foldl (fun m s => m ||| (1 <<< s.2)) 0

def withFresh (width size : Nat) (chosen : List Site) : Nat :=
  oldMask chosen ||| ((2 ^ (size - chosen.length) - 1) <<< width)

def extensions (available : List Site) (width minimum cost : Nat) : List Nat :=
  (select 0 available).flatMap fun chosen =>
    ((List.range 6).filter (fun size => decide
      (minimum ≤ size ∧ chosen.length ≤ size ∧ width + (size - chosen.length) ≤ 12 ∧
       cost + (size * (size - 1) / 2 - 1) ≤ 23))).map fun size => withFresh width size chosen

theorem extensions_spec (xs : List Site) (width minimum cost m : Nat) :
    m ∈ extensions xs width minimum cost ↔
    ∃ chosen : List Site, chosen.Sublist xs ∧ disjointFrom 0 chosen ∧
      ∃ size < 6, minimum ≤ size ∧ chosen.length ≤ size ∧ width + (size - chosen.length) ≤ 12 ∧
        cost + (size * (size - 1) / 2 - 1) ≤ 23 ∧ withFresh width size chosen = m := by
  simp only [extensions,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,select_spec]
  constructor
  · rintro ⟨s,⟨hs,hd⟩,n,⟨hn,k,lo,w,c⟩,eq⟩
    exact ⟨s,hs,hd,n,hn,k,lo,w,c,eq⟩
  · rintro ⟨s,hs,hd,n,hn,k,lo,w,c,eq⟩
    exact ⟨s,⟨hs,hd⟩,n,⟨hn,k,lo,w,c⟩,eq⟩

end E19Select
#print axioms E19Select.select_spec
#print axioms E19Select.extensions_spec

import E19FastPacked

namespace E19PaletteDecision
open E19Packed.Fast

/-- The five-color part of the census assigns one octal digit to each large line. -/
def decode : List Nat → Nat → List Row
  | [], _ => []
  | m :: ms, code => (m, code % 8) :: decode ms (code / 8)

def assigned : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | m :: ms, code, q => if q = m then code % 8 else assigned ms (code / 8) q

theorem assigned_mem (rows : List Nat) (code q : Nat) (h : q ∈ rows) :
    (q,assigned rows code q) ∈ decode rows code := by
  induction rows generalizing code with
  | nil => simp at h
  | cons m ms ih =>
    by_cases eq : q = m
    · subst q
      simp [assigned,decode]
    · rw [assigned,if_neg eq,decode]
      exact List.mem_cons_of_mem _ (ih _ (List.mem_cons.mp h |>.resolve_left eq))

def fiveOK (rows : List Nat) (code : Nat) : Bool :=
  scan 5 (decode rows code) (fun _ => 0)

/-- Every accepted record supplies a total coloring into five colors. Different
intersecting large lines get different colors, irrespective of their order. -/
theorem five_sound {rows : List Nat} {code : Nat} (ok : fiveOK rows code = true) :
    ∃ c : Nat → Fin 5, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n := by
  obtain ⟨bounds,conflicts⟩ := scan_spec 5 (decode rows code) (fun _ => 0) ok
  refine ⟨fun m => ⟨assigned rows code m % 5,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro m hm n hn different overlap equal
  have a := assigned_mem rows code m hm
  have b := assigned_mem rows code n hn
  have same := congrArg Fin.val equal
  change assigned rows code m % 5 = assigned rows code n % 5 at same
  rw [Nat.mod_eq_of_lt (bounds _ a).1,Nat.mod_eq_of_lt (bounds _ b).1] at same
  exact overlap (conflicts _ a _ b same different)

/-- A missing point, a five-coloring of the large lines, or a named member of
the previously checked full-color table exhausts the output record types. -/
inductive Verdict where
  | smaller
  | five (code : Nat)
  | table (index : Nat)

def accepts (bank : List (List Nat)) (rows : List Nat) : Verdict → Bool
  | .smaller => (List.range 12).any fun i => rows.all fun m => !(m.testBit i)
  | .five code => fiveOK rows code
  | .table i => match bank[i]? with
    | none => false
    | some target => rows.isPerm target

theorem accepted_cases {bank : List (List Nat)} {rows : List Nat} {v : Verdict}
    (ok : accepts bank rows v = true) :
    (∃ i < 12, ∀ m ∈ rows, m.testBit i = false) ∨
    (∃ c : Nat → Fin 5, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n) ∨
    (∃ target ∈ bank, rows.Perm target) := by
  cases v with
  | smaller =>
    obtain ⟨i,hi,hm⟩ := List.any_eq_true.mp ok
    exact Or.inl ⟨i,List.mem_range.mp hi,fun m h => by simpa using List.all_eq_true.mp hm m h⟩
  | five code => exact Or.inr (Or.inl (five_sound ok))
  | table i =>
    simp only [accepts] at ok
    cases h : bank[i]? with
    | none => simp [h] at ok
    | some target =>
      rw [h] at ok
      exact Or.inr (Or.inr ⟨target,List.mem_of_getElem? h,List.isPerm_iff.mp ok⟩)

/-- The exceptional branch carries a checked coloring of every large line
and every uncovered pair, after a permutation of the large-line list. -/
def Covered (rows : List Nat) : Prop :=
  (∃ i < 12, ∀ m ∈ rows, m.testBit i = false) ∨
  (∃ c : Nat → Fin 5, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n) ∨
  (∃ target code, rows.Perm target ∧ E19Packed.good 13 (target,code) = true)

theorem certified {bank : List (List Nat × Nat)} {rows : List Nat} {v : Verdict}
    (verified : bank.all (E19Packed.good 13) = true)
    (ok : accepts (bank.map Prod.fst) rows v = true) : Covered rows := by
  rcases accepted_cases ok with small | five | ⟨target,mem,perm⟩
  · exact Or.inl small
  · exact Or.inr (Or.inl five)
  · obtain ⟨⟨r,code⟩,found,eq⟩ := List.mem_map.mp mem
    change r = target at eq
    subst target
    exact Or.inr (Or.inr ⟨r,code,perm,List.all_eq_true.mp verified _ found⟩)

theorem cover_page {bank : List (List Nat × Nat)} {page : List (List Nat × Verdict)}
    (verified : bank.all (E19Packed.good 13) = true)
    (checked : page.all (fun e => accepts (bank.map Prod.fst) e.1 e.2) = true) :
    ∀ p ∈ page, Covered p.1 :=
  fun _ hp => certified verified (List.all_eq_true.mp checked _ hp)

end E19PaletteDecision
#print axioms E19PaletteDecision.assigned_mem
#print axioms E19PaletteDecision.five_sound
#print axioms E19PaletteDecision.accepted_cases
#print axioms E19PaletteDecision.certified
#print axioms E19PaletteDecision.cover_page

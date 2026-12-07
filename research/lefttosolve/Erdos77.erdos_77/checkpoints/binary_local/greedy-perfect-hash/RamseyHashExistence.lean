prelude
import RamseyHashColumn
import Init.Data.AC

namespace Erdos77HashConditional

private theorem length_uniform {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (fixed : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, fixed, ih, Nat.add_mul, Nat.add_comm]

theorem words_length {α : Type} (L : List α) : (words L).length = L.length ^ 5 := by
  let n := L.length
  unfold words
  have inner (a b c d : α) : (L.map (fun e => (⟨a,b,c,d,e⟩ : Word α))).length = n := by
    simp [n]
  rw [length_uniform L _ (n * (n * (n*n))) (fun a =>
    length_uniform L _ (n * (n*n)) (fun b =>
    length_uniform L _ (n*n) (fun c => length_uniform L _ n (inner a b c))))]
  simp [n,Nat.pow_succ,Nat.mul_comm]

def candidates (m : Nat) : List (Word (Fin m)) :=
  (words (List.finRange m)).filter fun t => decide t.rows.Nodup

def separated {m n : Nat} (H : Fin m → Fin n → Symbol) (t : Word (Fin m)) :=
  ∃ j : Fin n, t.colors (fun x => H x j) ∈ perms

/-- After n greedily chosen columns the uncovered population is at most
(601/625)^n of the original population, with all denominators cleared. -/
theorem iterated_columns {m : Nat} (n : Nat) (ts : List (Word (Fin m)))
    (distinct : ∀ t ∈ ts, t.rows.Nodup) :
    ∃ H : Fin m → Fin n → Symbol, ∃ rest : List (Word (Fin m)),
      rest.length * 625^n ≤ ts.length * 601^n ∧
      ∀ t ∈ ts, t ∈ rest ∨ separated H t := by
  induction n generalizing ts with
  | zero => exact ⟨fun _ => Fin.elim0,ts,Nat.le_refl _,fun t h => Or.inl h⟩
  | succ n ih =>
    obtain ⟨col,hcol⟩ := column_covers ts distinct
    let bad := missed col ts
    have bad_distinct : ∀ t ∈ bad, t.rows.Nodup :=
      fun t h => distinct t (List.mem_filter.mp h).1
    obtain ⟨F,rest,small,cover⟩ := ih bad bad_distinct
    let H : Fin m → Fin (n+1) → Symbol := fun x j => Fin.cases (motive := fun _ => Symbol) (col x) (F x) j
    refine ⟨H,rest,?_,?_⟩
    · rw [Nat.pow_succ,Nat.pow_succ]
      calc
        rest.length * (625 ^ n * 625) = (rest.length * 625^n) * 625 := by ac_rfl
        _ ≤ (bad.length * 601^n) * 625 := Nat.mul_le_mul_right _ small
        _ = (625 * bad.length) * 601^n := by ac_rfl
        _ ≤ (601 * ts.length) * 601^n := Nat.mul_le_mul_right _ hcol
        _ = ts.length * (601^n * 601) := by ac_rfl
    · intro t ht
      by_cases sep : t.colors col ∈ perms
      · exact Or.inr ⟨0,sep⟩
      · have hb : t ∈ bad := List.mem_filter.mpr ⟨ht,by simpa using sep⟩
        rcases cover t hb with yes | ⟨j,hj⟩
        · exact Or.inl yes
        · exact Or.inr ⟨j.succ,hj⟩

def tupleOf {m : Nat} (f : Fin 5 → Fin m) : Word (Fin m) := ⟨f 0,f 1,f 2,f 3,f 4⟩

private theorem tuple_mem {m : Nat} (f : Fin 5 → Fin m) (inj : ∀ a b, f a = f b → a=b) :
    tupleOf f ∈ candidates m := by
  have eq' (a b : Fin 5) : f a = f b ↔ a = b := ⟨inj a b,congrArg f⟩
  apply List.mem_filter.mpr
  constructor
  · simp only [words,List.mem_flatMap,List.mem_map]
    exact ⟨_,List.mem_finRange (f 0),_,List.mem_finRange (f 1),_,List.mem_finRange (f 2),
      _,List.mem_finRange (f 3),_,List.mem_finRange (f 4),rfl⟩
  · simp [tupleOf,Word.rows,List.nodup_cons,eq']

/-- A deterministic conditional-expectation proof of the five-perfect
hash bound. The entries of each column come from successive greedy choices. -/
theorem perfect_exists (m n : Nat) (small : m^5 * 601^n < 625^n) :
    ∃ H : Fin m → Fin n → Symbol, ∀ f : Fin 5 → Fin m,
      (∀ a b, f a = f b → a=b) → ∃ j, ∀ z : Symbol, ∃ a, H (f a) j = z := by
  obtain ⟨H,rest,hrest,hcover⟩ := iterated_columns n (candidates m)
    (fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2)
  have upper : (candidates m).length ≤ m^5 := by
    calc
      _ ≤ _ := List.length_filter_le _ _
      _ = m^5 := by rw [words_length,List.length_finRange]
  have empty : rest = [] := by
    have h := Nat.lt_of_le_of_lt (Nat.le_trans hrest (Nat.mul_le_mul_right _ upper)) small
    cases rest with
    | nil => rfl
    | cons t ts =>
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at h
      omega
  refine ⟨H,?_⟩
  intro f inj
  rcases hcover _ (tuple_mem f inj) with inrest | ⟨j,hj⟩
  · simp [empty] at inrest
  · refine ⟨j,?_⟩
    intro z
    have hz := perms_info.2.2 _ hj z
    simp only [tupleOf,Word.colors,Word.rows,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h | h | h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩

end Erdos77HashConditional

#print axioms Erdos77HashConditional.words_length
#print axioms Erdos77HashConditional.iterated_columns
#print axioms Erdos77HashConditional.perfect_exists

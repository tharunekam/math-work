prelude
import ExtremalRepacking
import Init.Classical

namespace ExtremalRepacking

/-- An indexed tight family. The fixed rows cover every other interior site. -/
structure TightFamily (allowed : Nat → Prop) (H m : Nat) where
  row : Fin m → Nat
  site : Fin m → Nat
  old : Nat → Nat
  distinct : ∀ i j, row i = row j → i = j
  valid : ∀ i, allowed (row i)
  interior : ∀ n, 1 ≤ n → n ≤ H →
    (∃ p, allowed p ∧ (∀ i, row i ≠ p) ∧ n % p = old p % p) ∨ ∃ i, n = site i

namespace TightFamily

noncomputable def assign {A : Nat → Prop} {H m} (T : TightFamily A H m)
    (v : Fin m → Nat) (p : Nat) : Nat := by
  classical
  exact if member : ∃ i, T.row i = p then v member.choose % p else T.old p

theorem assign_at {A : Nat → Prop} {H m} (T : TightFamily A H m)
    (v : Fin m → Nat) (i : Fin m) : T.assign v (T.row i) = v i % T.row i := by
  classical
  have member : ∃ j, T.row j = T.row i := ⟨i,rfl⟩
  have eq : member.choose = i := T.distinct _ _ member.choose_spec
  simp only [assign, dif_pos member, eq]

private theorem interval {A : Nat → Prop} {H m} (T : TightFamily A H m)
    (v : Fin m → Nat) (hit : ∀ j, ∃ i, T.site j % T.row i = v i % T.row i) :
    ∀ n, 1 ≤ n → n ≤ H → ∃ p, A p ∧ n % p = T.assign v p % p := by
  classical
  intro n lo hi
  cases T.interior n lo hi with
  | inl fixed =>
    obtain ⟨p,valid,outside,old⟩ := fixed
    have excluded : ¬ ∃ i, T.row i = p := fun ⟨i,e⟩ => outside i e
    exact ⟨p,valid,by simpa only [assign,dif_neg excluded] using old⟩
  | inr owned =>
    obtain ⟨j,eq⟩ := owned
    obtain ⟨i,inside⟩ := hit j
    exact ⟨T.row i,T.valid i,by simpa only [eq,assign_at,Nat.mod_mod] using inside⟩

private def swap {α : Type} [DecidableEq α] (i j a : α) : α :=
  if a=i then j else if a=j then i else a

private theorem invol {α : Type} [DecidableEq α] (i j a : α) :
    swap i j (swap i j a) = a := by
  by_cases ai : a=i
  · subst a; by_cases ij : i=j <;> simp_all [swap]
  · by_cases aj : a=j
    · subst a; simp [swap,ai]
    · simp [swap,ai,aj]

/-- Extremality forces all the represented sites to occupy different residues in every row. -/
theorem separate {A : Nat → Prop} {H m} (T : TightFamily A H m)
    (ext : ¬ Covers A (H+1)) (i j k : Fin m) (different : j ≠ k) :
    T.site j % T.row i ≠ T.site k % T.row i := by
  intro same
  let f := swap i j
  have inv : ∀ b, f (f b) = b := invol i j
  have inj : ∀ a b, f a = f b → a = b := fun a b e =>
    (inv a).symm.trans ((congrArg f e).trans (inv b))
  have fij : f i = j := by simp [f,swap]
  have separate : i ≠ f k := by
    intro e
    exact different (fij.symm.trans ((congrArg f e).trans (inv k)))
  let v (b : Fin m) := if b=f k then H+1 else T.site (f b)
  have hit : ∀ z, ∃ b, T.site z % T.row b = v b % T.row b := by
    intro z
    by_cases eq : z=k
    · exact ⟨i,by simpa only [eq,v,if_neg separate,fij] using same.symm⟩
    · have d : f z ≠ f k := fun e => eq (inj _ _ e)
      exact ⟨f z,by simp only [v,if_neg d,inv]⟩
  have no := right_survives ext (T.assign v) (T.interval v hit) (T.row (f k)) (T.valid _)
  apply no
  simp [assign_at,v]

/-- Every permutation of the private sites gives another full interval witness. -/
theorem permuted_cover {A : Nat → Prop} {H m} (T : TightFamily A H m)
    (f : Fin m → Fin m) (onto : ∀ j, ∃ i, f i = j) :
    ∀ n, 1 ≤ n → n ≤ H → ∃ p, A p ∧ n % p = T.assign (T.site ∘ f) p % p := by
  apply T.interval
  intro j
  obtain ⟨i,e⟩ := onto j
  exact ⟨i,by simp [e]⟩

/-- Distinct permutations have different *normalized* residue assignments. -/
theorem distinct_phases {A : Nat → Prop} {H m} (T : TightFamily A H m)
    (ext : ¬ Covers A (H+1)) (f g : Fin m → Fin m) {i : Fin m} (ne : f i ≠ g i) :
    T.assign (T.site ∘ f) (T.row i) ≠ T.assign (T.site ∘ g) (T.row i) := by
  simpa only [assign_at,Function.comp_apply] using T.separate ext i (f i) (g i) ne

end TightFamily
end ExtremalRepacking
#print axioms ExtremalRepacking.TightFamily.separate
#print axioms ExtremalRepacking.TightFamily.permuted_cover
#print axioms ExtremalRepacking.TightFamily.distinct_phases

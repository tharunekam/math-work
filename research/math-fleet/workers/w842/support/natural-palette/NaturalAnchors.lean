import EnumeratedPalette

namespace Erickson.EnumeratedPalette

def ordinal {a b : Nat} : Fin a ⊕ Fin b → Nat
  | .inl x => x.val
  | .inr y => a + y.val

/-- The first a naturals are left anchors, the next b are right anchors,
and everything else belongs to the single infinite background. -/
def project (a b i : Nat) : Anchor (Fin a) (Fin b) :=
  if h : i < a then some (.inl ⟨i,h⟩)
  else if k : i < a+b then some (.inr ⟨i-a,by omega⟩)
  else none

theorem project_ordinal {a b : Nat} (v : Fin a ⊕ Fin b) : project a b (ordinal v) = some v := by
  cases v with
  | inl x => simp [ordinal,project,x.isLt]
  | inr y =>
    have large : ¬ a+y.val < a := by omega
    have small : a+y.val < a+b := by have := y.isLt; omega
    simp [ordinal,project,large,small]

theorem ordinal_of_project {a b i : Nat} {v : Fin a ⊕ Fin b}
    (h : project a b i = some v) : ordinal v = i := by
  unfold project at h
  split at h
  · cases h
    rfl
  · rename_i hi
    split at h
    · cases h
      simp only [ordinal]
      omega
    · contradiction

noncomputable def selected (n : Nat) (P : Fin n → Prop) : List (Fin n) :=
  open Classical in (List.finRange n).filter fun x => decide (P x)

theorem mem_selected {n : Nat} (P : Fin n → Prop) (x : Fin n) :
    x ∈ selected n P ↔ P x := by
  classical
  simp [selected, List.mem_finRange]

theorem selected_unique {n : Nat} (P : Fin n → Prop) : (selected n P).Nodup := by
  classical
  apply List.Pairwise.filter
  exact List.nodup_finRange n

theorem fin_length_bound {n : Nat} {xs : List (Fin n)} (unique : xs.Nodup) : xs.length ≤ n := by
  have cover : xs ⊆ List.finRange n := fun {x} _ => List.mem_finRange x
  simpa only [List.length_finRange] using unique.length_le_of_subset cover

/-- The palette of every unbounded subset of the naturals has a unique finite
enumeration with one background color, one color per selected cross pair, and
one color per realized right-hand direction. -/
theorem concrete_palette {a b r : Nat} (mark : Fin b → Fin b → Option (Fin r))
    (S : Nat → Prop) (unbounded : ∀ n, ∃ j, n ≤ j ∧ S j) :
    let xs := selected a (fun x => S x.val)
    let ys := selected b (fun y => S (a+y.val))
    let ks := palette mark xs ys
    ks.Nodup ∧ (∀ k, Appears (project a b) mark S k ↔ k ∈ ks) ∧
      ks.length = 1 + xs.length * ys.length + (directions mark ys).length := by
  let xs := selected a (fun x => S x.val)
  let ys := selected b (fun y => S (a+y.val))
  refine ⟨palette_unique mark (selected_unique _) (selected_unique _), ?_, palette_length mark xs ys⟩
  intro k
  apply natural_palette
  · intro x
    rw [mem_selected]
    constructor
    · intro h
      exact ⟨x.val,h,project_ordinal (.inl x)⟩
    · rintro ⟨i,si,h⟩
      have hi : x.val = i := ordinal_of_project h
      exact hi.symm ▸ si
  · intro y
    rw [mem_selected]
    constructor
    · intro h
      exact ⟨a+y.val,h,project_ordinal (.inr y)⟩
    · rintro ⟨i,si,h⟩
      have hi : a+y.val = i := ordinal_of_project h
      exact hi.symm ▸ si
  · intro i j v hi hj
    exact (ordinal_of_project hi).symm.trans (ordinal_of_project hj)
  · refine ⟨a+b,?_⟩
    intro i bound
    have ha : ¬i < a := by omega
    have hb : ¬i < a+b := by omega
    simp [project, ha, hb]
  · exact unbounded

/-- No unbounded subset realizes precisely m colors whenever the finite
spectrum supplied by the direction geometry and the integer witness avoids m. -/
theorem concrete_avoids {a b q r m : Nat} (mark : Fin b → Fin b → Option (Fin r))
    (sat : ∀ ys : List (Fin b), ys.Nodup → q < ys.length → ∀ d, d ∈ directions mark ys)
    (avoid : ∀ x y z, x ≤ a → y ≤ b → z ≤ r → (q<y → z=r) → 1+x*y+z ≠ m)
    (S : Nat → Prop) (unbounded : ∀ n, ∃ j, n ≤ j ∧ S j) :
    ∃ ks : List (Color (Fin a) (Fin b) (Fin r)), ks.Nodup ∧ (∀ k, Appears (project a b) mark S k ↔ k ∈ ks) ∧ ks.length ≠ m := by
  let xs := selected a (fun x => S x.val)
  let ys := selected b (fun y => S (a+y.val))
  obtain ⟨hn,hm,hc⟩ := concrete_palette (a:=a) mark S unbounded
  refine ⟨palette mark xs ys, hn, hm, ?_⟩
  rw [palette_length]
  have hy : ys.Nodup := selected_unique _
  apply avoid
  · exact fin_length_bound (selected_unique _)
  · exact fin_length_bound hy
  · exact fin_length_bound (distinct_unique _)
  · intro large
    apply Nat.le_antisymm (fin_length_bound (distinct_unique _))
    have all : List.finRange r ⊆ directions mark ys := fun {d} _ => sat ys hy large d
    simpa only [List.length_finRange, directions] using (List.nodup_finRange r).length_le_of_subset all

/-- When all right-hand direction colors occur, every color in the specified
palette occurs on an edge of the natural-number coloring. -/
theorem concrete_onto {a b r : Nat} (mark : Fin b → Fin b → Option (Fin r))
    (onto : ∀ d, ∃ x y, x ≠ y ∧ mark x y = some d) (k : Color (Fin a) (Fin b) (Fin r)) :
    Appears (project a b) mark (fun _ => True) k := by
  have unbounded : ∀ n : Nat, ∃ j, n ≤ j ∧ True := fun n => ⟨n,Nat.le_refl _,trivial⟩
  obtain ⟨_,hm,_⟩ := concrete_palette (a:=a) mark (fun _ => True) unbounded
  apply (hm k).mpr
  rcases k with _ | (⟨x,y⟩ | d)
  · exact baseline_mem _ _ _
  · apply (cross_mem _ _ _ _ _).mpr
    exact ⟨(mem_selected _ _).mpr trivial,(mem_selected _ _).mpr trivial⟩
  · obtain ⟨x,y,ne,h⟩ := onto d
    exact (inside_mem _ _ _ _).mpr ⟨x,(mem_selected _ _).mpr trivial,
      y,(mem_selected _ _).mpr trivial,ne,h⟩

end Erickson.EnumeratedPalette

import NaturalAnchors

namespace Erickson.EnumeratedPalette

/-- A color actually present on a distinct pair in S. -/
def Seen {K : Type} (χ : Nat → Nat → K) (S : Nat → Prop) (k : K) : Prop :=
  ∃ i, S i ∧ ∃ j, S j ∧ i ≠ j ∧ χ i j = k

/-- A symmetric, onto c-coloring of the natural-number pairs for which no
unbounded subset has a duplicate-free enumeration of exactly m colors. -/
def Avoiding (c m : Nat) : Prop :=
  ∃ χ : Nat → Nat → Fin c, (∀ i j, χ i j = χ j i) ∧
    (∀ k, Seen χ (fun _ => True) k) ∧
    ∀ S : Nat → Prop, (∀ n, ∃ j, n ≤ j ∧ S j) →
      ∀ ks : List (Fin c), ks.Nodup → (∀ k, Seen χ S k ↔ k ∈ ks) → ks.length ≠ m

private theorem finite_labels {K : Type} [DecidableEq K] {c : Nat} (ks : List K)
    (nd : ks.Nodup) (full : ∀ k, k ∈ ks) (size : ks.length = c) :
    ∃ f : K → Fin c, Function.Injective f ∧ Function.Surjective f := by
  let index (k : K) : Fin ks.length := ⟨ks.idxOf k,List.idxOf_lt_length_iff.mpr (full k)⟩
  let f (k : K) : Fin c := Fin.cast size (index k)
  refine ⟨f, ?_, ?_⟩
  · intro x y eq
    have h : index x = index y := Fin.ext (congrArg (fun i : Fin c => i.val) eq)
    have hx : ks.get (index x) = x := List.getElem_idxOf _
    have hy : ks.get (index y) = y := List.getElem_idxOf _
    exact hx.symm.trans ((congrArg ks.get h).trans hy)
  · intro i
    have bound : i.val < ks.length := size.symm ▸ i.isLt
    refine ⟨ks[i.val],Fin.ext ?_⟩
    exact nd.idxOf_getElem _ bound

theorem avoiding_of_shade {a b q r c m : Nat} (count : c = 1+a*b+r)
    (shade : Fin b → Fin b → Fin r) (symmetric : ∀ x y, shade x y = shade y x)
    (onto : ∀ d, ∃ x y, x ≠ y ∧ shade x y = d)
    (saturation : ∀ ys : List (Fin b), ys.Nodup → q < ys.length → ∀ d,
      ∃ x ∈ ys, ∃ y ∈ ys, x ≠ y ∧ shade x y = d)
    (avoid : ∀ x y z, x ≤ a → y ≤ b → z ≤ r → (q < y → z = r) → 1+x*y+z ≠ m) :
    Avoiding c m := by
  let mark (x y : Fin b) : Option (Fin r) := some (shade x y)
  have all (d : Fin r) : ∃ x y, x ≠ y ∧ mark x y = some d := by
    obtain ⟨x,y,ne,h⟩ := onto d
    exact ⟨x,y,ne,congrArg some h⟩
  have saturates (ys : List (Fin b)) (nd : ys.Nodup) (long : q < ys.length) (d : Fin r) :
      d ∈ directions mark ys := by
    obtain ⟨x,hx,y,hy,ne,h⟩ := saturation ys nd long d
    exact (mem_directions _ _ _).mpr ⟨x,hx,y,hy,ne,congrArg some h⟩
  let xs := List.finRange a
  let ys := List.finRange b
  let fullList := palette mark xs ys
  have covers (k : Color (Fin a) (Fin b) (Fin r)) : k ∈ fullList := by
    rcases k with _ | (⟨x,y⟩ | d)
    · exact baseline_mem _ _ _
    · exact (cross_mem _ _ _ _ _).mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
    · obtain ⟨x,y,ne,h⟩ := all d
      exact (inside_mem _ _ _ _).mpr ⟨x,List.mem_finRange _,y,List.mem_finRange _,ne,h⟩
  have allDirs : List.finRange r ⊆ directions mark ys := by
    intro d _
    obtain ⟨x,y,ne,h⟩ := all d
    exact (mem_directions _ _ _).mpr ⟨x,List.mem_finRange _,y,List.mem_finRange _,ne,h⟩
  have directionsCount : (directions mark ys).length = r := by
    apply Nat.le_antisymm (fin_length_bound (distinct_unique _))
    simpa only [List.length_finRange, directions] using (List.nodup_finRange r).length_le_of_subset allDirs
  have total : fullList.length = c := by
    calc
      fullList.length = 1 + xs.length * ys.length + (directions mark ys).length := palette_length _ _ _
      _ = c := by rw [directionsCount]; simpa only [xs,ys,List.length_finRange] using count.symm
  obtain ⟨f,inj,surj⟩ := finite_labels fullList
    (palette_unique mark (List.nodup_finRange a) (List.nodup_finRange b)) covers total
  let χ (i j : Nat) := f (edge mark (project a b i) (project a b j))
  have seen (S : Nat → Prop) (k : Fin c) :
      Seen χ S k ↔ ∃ u, Appears (project a b) mark S u ∧ f u = k := by
    constructor
    · rintro ⟨i,hi,j,hj,ne,h⟩
      exact ⟨_,⟨i,hi,j,hj,ne,rfl⟩,h⟩
    · rintro ⟨u,⟨i,hi,j,hj,ne,h⟩,rfl⟩
      exact ⟨i,hi,j,hj,ne,congrArg f h⟩
  refine ⟨χ,fun i j => congrArg f (edge_sym _ (fun x y => congrArg some (symmetric x y)) _ _), ?_, ?_⟩
  · intro k
    obtain ⟨u,h⟩ := surj k
    exact (seen _ _).mpr ⟨u,concrete_onto mark all u,h⟩
  · intro S unbounded ks unique complete
    obtain ⟨us,nd,mem,ne⟩ := concrete_avoids mark saturates avoid S unbounded
    have same (k : Fin c) : k ∈ ks ↔ k ∈ us.map f := by
      rw [← complete, seen, List.mem_map]
      exact exists_congr (fun u => and_congr_left (fun _ => mem u))
    have unique' : (us.map f).Nodup := List.Pairwise.map f (fun _ _ h eq => h (inj eq)) nd
    have le := unique.length_le_of_subset (fun {k} h => (same k).mp h)
    have ge := unique'.length_le_of_subset (fun {k} h => (same k).mpr h)
    simpa only [Nat.le_antisymm le ge, List.length_map] using ne

end Erickson.EnumeratedPalette

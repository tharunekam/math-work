import Bridge

namespace Erdos132.CycleOnSet

open Finset
open scoped Classical
open Erdos132.FiveBridge (Plane edge)

/-- The lexicographic slot of a pair; diagonal values are unused. -/
@[expose] def label : Fin 5 → Fin 5 → Fin 10 :=
  ![![0,0,1,2,3], ![0,0,4,5,6], ![1,4,0,7,8], ![2,5,7,0,9], ![3,6,8,9,0]]

private theorem ends :
    ∀ i j : Fin 5, i ≠ j → edge (label i j) = (i,j) ∨ edge (label i j) = (j,i) := by decide

@[expose] def Lengths (p : Fin 5 → Plane) (a b : ℝ) (f : Fin 10 → Bool) : Prop :=
  ∀ k, dist (p (edge k).1) (p (edge k).2)^2 = if f k then b else a

/-- Transport the five-point colored-graph classifier to degree counts on an arbitrary Finset. -/
theorem classifier_to_finset
    (few : ∀ (p : Fin 5 → Plane), Function.Injective p → ∀ (a b : ℝ), 0 < a → 0 < b →
      ∀ (f : Fin 10 → Bool), (univ.filter (fun k => f k = true)).card ≤ 4 →
      Lengths p a b f → False)
    (cycle : ∀ (p : Fin 5 → Plane), Function.Injective p → ∀ (a b : ℝ), 0 < a → 0 < b →
      ∀ (f : Fin 10 → Bool), (univ.filter (fun k => f k = true)).card = 5 →
      Lengths p a b f →
      ∀ i : Fin 5, ((univ.erase i).filter (fun j => f (label i j) = true)).card = 2)
    (S : Finset Plane) (a b : ℝ) (hs : S.card = 5) (ha : 0 < a) (hb : 0 < b)
    (htwo : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b)
    (x : Plane) (hx : x ∈ S) : (S.filter (fun y => dist x y = a)).card = 2 := by
  classical
  let e := (S.equivFinOfCardEq hs).symm
  let p : Fin 5 → Plane := fun i => (e i).val
  have hp : Function.Injective p := fun _ _ he => e.injective (Subtype.ext he)
  have inside (i : Fin 5) : p i ∈ S := (e i).property
  have all (y : Plane) (hy : y ∈ S) : ∃ j, p j = y :=
    ⟨e.symm ⟨y,hy⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let d := fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2)
  let f := fun k : Fin 10 => decide (d k = a)
  let g := fun k : Fin 10 => !(f k)
  have hends : ∀ k : Fin 10, (edge k).1 ≠ (edge k).2 := by decide
  have hf : Lengths p (b^2) (a^2) f := by
    intro k
    change d k ^ 2 = if f k then a^2 else b^2
    by_cases h : d k = a
    · simp [f,h]
    · have hlong := (htwo _ (inside _) _ (inside _) (hp.ne (hends k))).resolve_left h
      have hfalse : f k = false := by simp [f,h]
      change d k = b at hlong
      simp [hfalse,hlong]
  have hg : Lengths p (a^2) (b^2) g := by
    intro k
    have h := hf k
    cases hbit : f k <;> simpa [g,hbit] using h
  have bpos : 0 < b ^ 2 := sq_pos_of_pos hb
  have apos : 0 < a ^ 2 := sq_pos_of_pos ha
  have nf : 5 ≤ (univ.filter (fun k => f k = true)).card := by
    by_contra! h
    exact few p hp _ _ bpos apos f (by omega) hf
  have ng : 5 ≤ (univ.filter (fun k => g k = true)).card := by
    by_contra! h
    exact few p hp _ _ apos bpos g (by omega) hg
  have parts := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (fun k => f k = true)
  have comp : (univ.filter (fun k => ¬ f k = true)) = univ.filter (fun k => g k = true) := by
    ext k
    cases hk : f k <;> simp [g,hk]
  rw [comp] at parts
  simp only [card_univ, Fintype.card_fin] at parts
  have n5 : (univ.filter (fun k => f k = true)).card = 5 := by omega
  obtain ⟨i,rfl⟩ := all x hx
  have degree := cycle p hp _ _ bpos apos f n5 hf i
  have char (j : Fin 5) (hne : i ≠ j) : f (label i j) = true ↔ dist (p i) (p j) = a := by
    rcases ends i j hne with he | he
    · simp [f,d,he]
    · simp [f,d,he,dist_comm (p j) (p i)]
  let emb : Fin 5 ↪ Plane := ⟨p,hp⟩
  have eqset : S.filter (fun y => dist (p i) y = a) =
      (((univ.erase i).filter (fun j => f (label i j) = true)).map emb) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hdist⟩ := mem_filter.mp hy
      obtain ⟨j,rfl⟩ := all y hy
      have hij : i ≠ j := by rintro rfl; simp at hdist; linarith
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm,mem_univ _⟩,
        (char j hij).mpr hdist⟩,rfl⟩
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      obtain ⟨hj,hbit⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨inside _,(char _ (mem_erase.mp hj).1.symm).mp hbit⟩
  rw [eqset,card_map,degree]

end Erdos132.CycleOnSet

#print axioms Erdos132.CycleOnSet.classifier_to_finset

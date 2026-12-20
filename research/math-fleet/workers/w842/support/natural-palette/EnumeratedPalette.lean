import Init

/-! An executable list of the distinct colors seen by a chosen set of vertices.
Pair labels are disjoint from right-hand directions and the background. -/
namespace Erickson.EnumeratedPalette

variable {A B D : Type}

abbrev Color (A B D : Type) := Option ((A × B) ⊕ D)
abbrev Anchor (A B : Type) := Option (A ⊕ B)

def product (xs : List A) (ys : List B) := xs.flatMap fun x => ys.map (x, ·)

theorem mem_product (xs : List A) (ys : List B) (x : A) (y : B) :
    (x,y) ∈ product xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp only [product, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨hi,hj⟩
  · rintro ⟨hi,hj⟩
    exact ⟨x,hi,y,hj,rfl⟩

theorem product_length (xs : List A) (ys : List B) :
    (product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    change ((ys.map (x, ·)) ++ product xs ys).length = (xs.length+1)*ys.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem map_unique {α β : Type} {xs : List α} (h : xs.Nodup)
    (f : α → β) (inj : ∀ u v, f u = f v → u = v) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun u v ne eq => ne (inj u v eq)) h

theorem product_unique {xs : List A} {ys : List B} (hx : xs.Nodup) (hy : ys.Nodup) :
    (product xs ys).Nodup := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hx
    change ((ys.map (x, ·)) ++ product xs ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨map_unique hy _ (fun u v eq => (Prod.mk.inj eq).2), ih tail, ?_⟩
    intro p hp z hz eq
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    subst z
    exact fresh ((mem_product xs ys x y).mp hz).1

def distinct [DecidableEq D] : List D → List D
  | [] => []
  | d :: ds =>
    let tail := distinct ds
    if d ∈ tail then tail else d :: tail

theorem mem_distinct [DecidableEq D] (d : D) (ds : List D) :
    d ∈ distinct ds ↔ d ∈ ds := by
  induction ds with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases seen : x ∈ distinct xs
    · simp only [distinct, if_pos seen, List.mem_cons]
      exact ⟨fun h => Or.inr (ih.mp h), fun h => h.elim (fun eq => eq ▸ seen) ih.mpr⟩
    · simp only [distinct, if_neg seen, List.mem_cons, ih]

theorem distinct_unique [DecidableEq D] (ds : List D) : (distinct ds).Nodup := by
  induction ds with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ distinct xs <;> simp [distinct, h, ih]

def directions [DecidableEq B] [DecidableEq D] (mark : B → B → Option D) (ys : List B) : List D :=
  distinct (ys.flatMap fun x => ys.filterMap fun y => if x = y then none else mark x y)

theorem mem_directions [DecidableEq B] [DecidableEq D] (mark : B → B → Option D)
    (ys : List B) (d : D) : d ∈ directions mark ys ↔
    ∃ x, x ∈ ys ∧ ∃ y, y ∈ ys ∧ x ≠ y ∧ mark x y = some d := by
  simp only [directions, mem_distinct, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    by_cases eq : x = y
    · simp [eq] at h
    · exact ⟨x,hx,y,hy,eq,by simpa [eq] using h⟩
  · rintro ⟨x,hx,y,hy,ne,h⟩
    exact ⟨x,hx,y,hy,by simpa [ne] using h⟩

def cross (p : A × B) : Color A B D := some (.inl p)
def inside (d : D) : Color A B D := some (.inr d)

def palette [DecidableEq B] [DecidableEq D]
    (mark : B → B → Option D) (xs : List A) (ys : List B) : List (Color A B D) :=
  none :: ((product xs ys).map cross ++ (directions mark ys).map inside)

theorem palette_length [DecidableEq B] [DecidableEq D]
    (mark : B → B → Option D) (xs : List A) (ys : List B) :
    (palette mark xs ys).length = 1 + xs.length * ys.length + (directions mark ys).length := by
  simp only [palette, List.length_cons, List.length_append, List.length_map, product_length]
  omega

theorem palette_unique [DecidableEq B] [DecidableEq D]
    (mark : B → B → Option D) {xs : List A} {ys : List B} (hx : xs.Nodup) (hy : ys.Nodup) :
    (palette mark xs ys).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨p,_,h⟩ := List.mem_map.mp mem
      cases h
    · obtain ⟨p,_,h⟩ := List.mem_map.mp mem
      cases h
  · apply List.nodup_append.mpr
    refine ⟨map_unique (product_unique hx hy) _ (fun _ _ h => Sum.inl.inj (Option.some.inj h)),
      map_unique (distinct_unique _) _ (fun _ _ h => Sum.inr.inj (Option.some.inj h)), ?_⟩
    intro u hu v hv eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
    cases eq


theorem baseline_mem [DecidableEq B] [DecidableEq D]
    (mark : B → B → Option D) (xs : List A) (ys : List B) : none ∈ palette mark xs ys := by
  simp [palette]

theorem cross_mem [DecidableEq B] [DecidableEq D] (mark : B → B → Option D)
    (xs : List A) (ys : List B) (x : A) (y : B) :
    cross (D:=D) (x,y) ∈ palette mark xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [palette, cross, inside, mem_product]

theorem inside_mem [DecidableEq B] [DecidableEq D] (mark : B → B → Option D)
    (xs : List A) (ys : List B) (d : D) :
    inside d ∈ palette mark xs ys ↔ ∃ x, x ∈ ys ∧ ∃ y, y ∈ ys ∧ x ≠ y ∧ mark x y = some d := by
  simp [palette, cross, inside, mem_directions]

def edge (mark : B → B → Option D) : Anchor A B → Anchor A B → Color A B D
  | some (.inl x), some (.inr y) => cross (x,y)
  | some (.inr y), some (.inl x) => cross (x,y)
  | some (.inr x), some (.inr y) => (mark x y).map fun d => Sum.inr d
  | _, _ => none

theorem edge_sym (mark : B → B → Option D) (symmetric : ∀ x y, mark x y = mark y x)
    (x y : Anchor A B) : edge mark x y = edge mark y x := by
  rcases x with _ | (x|x) <;> rcases y with _ | (y|y) <;>
    first | rfl | exact congrArg (Option.map Sum.inr) (symmetric _ _)

/-- A color is actually witnessed by two distinct natural vertices in S. -/
def Appears (p : Nat → Anchor A B) (mark : B → B → Option D)
    (S : Nat → Prop) (k : Color A B D) : Prop :=
  ∃ i, S i ∧ ∃ j, S j ∧ i ≠ j ∧ edge mark (p i) (p j) = k

/-- An unbounded set sees the background edge twice past any finite cutoff.
A selected nonbackground anchor has only one preimage. -/
theorem natural_palette [DecidableEq B] [DecidableEq D] (p : Nat → Anchor A B)
    (mark : B → B → Option D) (S : Nat → Prop) (xs : List A) (ys : List B)
    (hx : ∀ x, x ∈ xs ↔ ∃ i, S i ∧ p i = some (.inl x))
    (hy : ∀ y, y ∈ ys ↔ ∃ i, S i ∧ p i = some (.inr y))
    (single : ∀ i j v, p i = some v → p j = some v → i = j)
    (tail : ∃ N, ∀ i, N ≤ i → p i = none)
    (unbounded : ∀ n, ∃ j, n ≤ j ∧ S j) (k : Color A B D) :
    Appears p mark S k ↔ k ∈ palette mark xs ys := by
  constructor
  · rintro ⟨i,hi,j,hj,ne,rfl⟩
    rcases hp : p i with _|(x|x) <;> rcases hq : p j with _|(y|y)
    all_goals first | exact baseline_mem mark xs ys | skip
    · exact (cross_mem mark xs ys x y).mpr ⟨(hx x).mpr ⟨i,hi,hp⟩,(hy y).mpr ⟨j,hj,hq⟩⟩
    · exact (cross_mem mark xs ys y x).mpr ⟨(hx y).mpr ⟨j,hj,hq⟩,(hy x).mpr ⟨i,hi,hp⟩⟩
    · have different : x ≠ y := by
        intro same
        subst y
        exact ne (single i j _ hp hq)
      cases hm : mark x y with
      | none => simpa only [edge,hm,Option.map_none] using baseline_mem mark xs ys
      | some d =>
        have h := (inside_mem mark xs ys d).mpr
          ⟨x,(hy x).mpr ⟨i,hi,hp⟩,y,(hy y).mpr ⟨j,hj,hq⟩,different,hm⟩
        simpa only [edge,hm,Option.map_some,inside] using h
  · intro mem
    rcases k with _ | (⟨x,y⟩ | d)
    · obtain ⟨N,all⟩ := tail
      obtain ⟨i,hin,hi⟩ := unbounded N
      obtain ⟨j,hjn,hj⟩ := unbounded (i+1)
      exact ⟨i,hi,j,hj,by omega,by rw [all i hin,all j (by omega)]; rfl⟩
    · obtain ⟨hx',hy'⟩ := (cross_mem mark xs ys x y).mp mem
      obtain ⟨i,hi,hp⟩ := (hx x).mp hx'
      obtain ⟨j,hj,hq⟩ := (hy y).mp hy'
      have ne : i ≠ j := by
        intro eq
        subst j
        rw [hp] at hq
        cases hq
      exact ⟨i,hi,j,hj,ne,by rw [hp,hq]; rfl⟩
    · obtain ⟨x,hx',y,hy',different,hm⟩ := (inside_mem mark xs ys d).mp mem
      obtain ⟨i,hi,hp⟩ := (hy x).mp hx'
      obtain ⟨j,hj,hq⟩ := (hy y).mp hy'
      have ne : i ≠ j := by
        intro eq
        subst j
        exact different (Sum.inr.inj (Option.some.inj (hp.symm.trans hq)))
      exact ⟨i,hi,j,hj,ne,by simp only [hp,hq,edge,hm,Option.map_some]⟩

end Erickson.EnumeratedPalette

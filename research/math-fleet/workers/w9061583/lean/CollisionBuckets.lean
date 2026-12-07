module
prelude
public import CollisionQuad

@[expose] public section

namespace Erdos28.CollisionEnergy

private theorem bucket_zero_mass {α : Type} (xs : List α) : mass xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [mass,Nat.zero_add] using ih

private theorem bucket_mass_congr {α : Type} (xs : List α) (f g : α → Nat)
    (same : ∀ x, x ∈ xs → f x = g x) : mass xs f = mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + mass xs f = g x + mass xs g
    rw [same x (by simp), ih (fun y hy => same y (List.mem_cons_of_mem x hy))]

private theorem bucket_left_scale {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    mass xs (fun x => c*f x) = c*mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [mass,ih,Nat.mul_add]

private theorem bucket_right_scale {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    mass xs (fun x => f x*c) = mass xs f*c := by
  simpa only [Nat.mul_comm c] using bucket_left_scale xs c f

/-- All ordered pairs, with both occurrences when the two summands differ. -/
noncomputable def pairs (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap (fun a => xs.map (fun b => (a,b)))

private theorem append_mass {α : Type} (xs ys : List α) (f : α → Nat) :
    mass (xs++ys) f = mass xs f + mass ys f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.cons_append,mass,ih,Nat.add_assoc]

private theorem map_mass {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    mass (xs.map f) g = mass xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,mass,ih]

private theorem flat_mass {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    mass (xs.flatMap f) g = mass xs (fun x => mass (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,append_mass,mass,ih]

theorem pairs_mass (xs : List Nat) (f : Nat × Nat → Nat) :
    mass (pairs xs) f = mass xs (fun a => mass xs (fun b => f (a,b))) := by
  simp only [pairs,flat_mass,map_mass]

def countKey {α β : Type} [DecidableEq β] (xs : List α) (key : α → β) (k : β) : Nat :=
  mass xs (fun x => indicator (key x=k))

/-- Every occurring key is counted exactly once in the chosen list of bins. -/
def coversOnce {α β : Type} [DecidableEq β] (xs : List α) (key : α → β)
    (bins : List β) : Prop :=
  ∀ x, x ∈ xs → mass bins (fun k => indicator (key x=k)) = 1

private theorem same_bin {β : Type} [DecidableEq β] (bins : List β) (p q : β)
    (once : mass bins (fun k => indicator (p=k)) = 1) :
    mass bins (fun k => indicator (p=k)*indicator (q=k)) = indicator (p=q) := by
  cases Classical.em (p=q) with
  | inl h =>
    subst q
    calc
      _ = mass bins (fun k => indicator (p=k)) := by
        apply bucket_mass_congr
        intro k _
        cases Classical.em (p=k) with
        | inl hk => simp [indicator,hk]
        | inr hk => simp [indicator,hk]
      _ = _ := by simpa [indicator] using once
  | inr h =>
    calc
      _ = mass bins (fun _ => 0) := by
        apply bucket_mass_congr
        intro k _
        cases Classical.em (p=k) with
        | inl hp =>
          have hq : q≠k := fun e => h (hp.trans e.symm)
          simp [indicator,hq]
        | inr hp => simp [indicator,hp]
      _ = _ := by simp [bucket_zero_mass,indicator,h]

/-- Sum-of-squared multiplicities equals the number of colliding ordered records. -/
theorem bucket_squares {α β : Type} [DecidableEq β] (xs : List α) (key : α → β)
    (bins : List β) (hits : coversOnce xs key bins) :
    mass bins (fun k => countKey xs key k ^ 2) =
      mass xs (fun x => mass xs (fun y => indicator (key x=key y))) := by
  calc
    _ = mass bins (fun k => mass xs (fun x => mass xs (fun y =>
          indicator (key x=k)*indicator (key y=k)))) := by
      apply bucket_mass_congr
      intro k _
      simp only [bucket_left_scale,bucket_right_scale,countKey,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    _ = mass xs (fun x => mass bins (fun k => mass xs (fun y =>
          indicator (key x=k)*indicator (key y=k)))) :=
      swap bins xs (fun k x => mass xs (fun y => indicator (key x=k)*indicator (key y=k)))
    _ = _ := by
      apply bucket_mass_congr
      intro x hx
      rw [swap bins xs]
      apply bucket_mass_congr
      intro y _
      exact same_bin bins (key x) (key y) (hits x hx)

def sumKey (p : Nat × Nat) : Nat := p.1+p.2
def diffKey (p : Nat × Nat) : Int := diff p.1 p.2

theorem sum_squares_eq_difference_squares (xs : List Nat) (sumBins : List Nat)
    (diffBins : List Int) (hs : coversOnce (pairs xs) sumKey sumBins)
    (hd : coversOnce (pairs xs) diffKey diffBins) :
    mass sumBins (fun s => countKey (pairs xs) sumKey s ^ 2) =
      mass diffBins (fun h => countKey (pairs xs) diffKey h ^ 2) := by
  rw [bucket_squares _ _ _ hs,bucket_squares _ _ _ hd]
  simp only [pairs_mass,sumKey,diffKey]
  exact sum_eq_difference_quads xs


/-- Keep the last occurrence of each key. Each recursive branch uses the original tail. -/
noncomputable def binsOf {β : Type} [DecidableEq β] : List β → List β
  | [] => []
  | x :: xs => if x ∈ xs then binsOf xs else x :: binsOf xs

theorem bin_multiplicity {β : Type} [DecidableEq β] (xs : List β) (v : β) :
    mass (binsOf xs) (fun k => indicator (v=k)) = indicator (v ∈ xs) := by
  induction xs with
  | nil => simp [binsOf,mass,indicator]
  | cons x xs ih =>
    cases Classical.em (x ∈ xs) with
    | inl hx =>
      simp only [binsOf,if_pos hx,ih]
      cases Classical.em (v=x) with
      | inl hv => subst v; simp [indicator,hx]
      | inr hv => simp [indicator,hv]
    | inr hx =>
      simp only [binsOf,if_neg hx,mass,ih]
      cases Classical.em (v=x) with
      | inl hv => subst v; simp [indicator,hx]
      | inr hv => simp [indicator,hv]

theorem own_bins_cover {α β : Type} [DecidableEq β] (xs : List α) (key : α → β) :
    coversOnce xs key (binsOf (xs.map key)) := by
  intro x hx
  rw [bin_multiplicity]
  have h : key x ∈ xs.map key := List.mem_map.mpr ⟨x,hx,rfl⟩
  simp [indicator,h]

/-- Energy identity evaluated on the exact, automatically enumerated sum and difference supports. -/
theorem finite_energy_identity (xs : List Nat) :
    mass (binsOf ((pairs xs).map sumKey)) (fun s => countKey (pairs xs) sumKey s ^ 2) =
      mass (binsOf ((pairs xs).map diffKey)) (fun h => countKey (pairs xs) diffKey h ^ 2) :=
  sum_squares_eq_difference_squares xs _ _ (own_bins_cover _ _) (own_bins_cover _ _)

#print axioms finite_energy_identity

#print axioms sum_eq_difference_quads
#print axioms bucket_squares
#print axioms sum_squares_eq_difference_squares

end Erdos28.CollisionEnergy

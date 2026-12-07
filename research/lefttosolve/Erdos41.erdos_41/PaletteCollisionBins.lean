module
prelude
public import FiniteWindowDuality
public import Init.Data.List.Count
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.PaletteCollisionBins
open IntegerHistogram
variable {α : Type}

private theorem nat_total (xs : List α) (f : α → Nat) :
    total (fun x => (f x : Int)) xs = ((xs.map f).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,ih]

private theorem total_one (xs : List α) :
    total (fun _ => (1:Int)) xs = (xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih,Int.add_comm]

theorem nat_cauchy (xs : List α) (f g : α → Nat) :
    ((xs.map (fun x => f x*g x)).sum)^2 ≤
      (xs.map (fun x => (f x)^2)).sum * (xs.map (fun x => (g x)^2)).sum := by
  have h := FiniteWindowDuality.cauchy xs (fun x => (f x:Int)) (fun x => (g x:Int))
  simp only [←Int.natCast_mul,←Int.natCast_pow,nat_total] at h
  exact Int.ofNat_le.mp h

theorem one_cauchy (xs : List α) (f : α → Nat) :
    (xs.map f).sum^2 ≤ xs.length*(xs.map (fun x => (f x)^2)).sum := by
  have h := IntegerHistogram.finite_cauchy (fun x => (f x:Int)) xs
  simp only [←Int.natCast_pow,nat_total,total_one,←Int.natCast_mul] at h
  exact Int.ofNat_le.mp h

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_single (keys : List Nat) (k c : Nat) (nd : keys.Nodup) :
    (keys.map (fun j => if k=j then c else 0)).sum = if k∈keys then c else 0 := by
  induction keys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rcases Decidable.em (k=y) with eq|ne
    · subst y
      simp [ih tail,absent]
    · simp [ih tail,ne]

def occupancy (key : α → Nat) (xs : List α) (j : Nat) : Nat :=
  (xs.filter (fun x => decide (key x=j))).length

/-- Reindex a sum over sites by an arbitrary bounded palette. -/
theorem grouped (key : α → Nat) (xs : List α) (q : Nat) (w : Nat → Nat)
    (inside : ∀x∈xs,key x<q) :
    ((List.range q).map (fun j => occupancy key xs j*w j)).sum =
      (xs.map (fun x => w (key x))).sum := by
  induction xs with
  | nil =>
    simp [occupancy,List.map_const',List.sum_replicate_nat]
  | cons x xs ih =>
    have mem : key x ∈ List.range q := List.mem_range.mpr (inside x (.head _))
    have tail := ih (fun y hy => inside y (.tail _ hy))
    have term (j : Nat) : occupancy key (x::xs) j*w j =
        (if key x=j then w (key x) else 0)+occupancy key xs j*w j := by
      rcases Decidable.em (key x=j) with eq|ne
      · simp [occupancy,eq,Nat.add_mul,Nat.add_comm]
      · simp [occupancy,ne]
    simp only [term,sum_add,sum_single (List.range q) (key x) (w (key x)) List.nodup_range,
      if_pos mem,tail,List.map_cons,List.sum_cons]

noncomputable def allPairs (xs : List α) : List (α×α) :=
  xs.flatMap (fun x => xs.map (fun y => (x,y)))

noncomputable def coincidences (xs : List α) (key : α → Nat) : List (α×α) :=
  (allPairs xs).filter (fun p => decide (key p.1=key p.2))

private theorem hits_length (xs : List α) (key : α → Nat) :
    (coincidences xs key).length = (xs.map (fun x => occupancy key xs (key x))).sum := by
  change ((allPairs xs).filter _).length = _
  rw [←List.countP_eq_length_filter]
  unfold allPairs
  rw [List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change (xs.map (fun y => (x,y))).countP (fun p => decide (key p.1=key p.2)) = _
  rw [List.countP_map, List.countP_eq_length_filter]
  unfold occupancy
  apply congrArg List.length
  apply List.filter_congr
  intro y _
  change decide (key x=key y) = decide (key y=key x)
  rcases Decidable.em (key x=key y) with same|ne
  · simp [same]
  · simp [ne,Ne.symm ne]

/-- A set of q palette cells forces at least the usual quadratic number
of actual equal-cell ordered pairs, valid for arbitrary repeated inputs. -/
theorem collisions (xs : List α) (key : α → Nat) (q : Nat) (inside : ∀x∈xs,key x<q) :
    xs.length^2 ≤ q*(coincidences xs key).length := by
  have mass := grouped key xs q (fun _ => 1) inside
  have energy := grouped key xs q (occupancy key xs) inside
  have cs := one_cauchy (List.range q) (occupancy key xs)
  have ones : (xs.map (fun _ => 1)).sum = xs.length := by
    simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one]
  simp only [Nat.mul_one,ones] at mass
  simp only [←Nat.pow_two] at energy
  rw [List.length_range,mass,energy,←hits_length] at cs
  exact cs

/-- Squared bin occupancies enumerate actual ordered equal-code pairs. -/
theorem energy_count (xs : List α) (key : α → Nat) (q : Nat)
    (inside : ∀x∈xs,key x<q) :
    ((List.range q).map (fun j => (occupancy key xs j)^2)).sum =
      (coincidences xs key).length := by
  have h := grouped key xs q (occupancy key xs) inside
  simpa only [←Nat.pow_two,←hits_length] using h

end Erdos41.PaletteCollisionBins
#print axioms Erdos41.PaletteCollisionBins.nat_cauchy
#print axioms Erdos41.PaletteCollisionBins.grouped
#print axioms Erdos41.PaletteCollisionBins.collisions
#print axioms Erdos41.PaletteCollisionBins.energy_count

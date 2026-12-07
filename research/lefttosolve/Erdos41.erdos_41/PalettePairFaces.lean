module
prelude
public import PaletteProductTest
public import PaletteCollisionBins
public import Init.Data.Fin.Lemmas

@[expose] public section
namespace Erdos41.PalettePairFaces
open PaletteProductTest PaletteCollisionBins

variable {α : Type}

structure Palette (α : Type) where
  a : Nat
  b : Nat
  tag : α → Fin (a+1)

def Palette.axis (p : Palette α) : Axis (α×α) :=
  ⟨p.a,p.b,fun xy => decide (p.tag xy.1 = p.tag xy.2)⟩

def joinKey (p : Palette α) (key : α → Nat) (x : α) :=
  key x*(p.a+1)+(p.tag x).val

private theorem join_small (p : Palette α) (key : α → Nat) {x : α} {t : Nat}
    (old : key x<t) : joinKey p key x<t*(p.a+1) := by
  have step := Nat.mul_le_mul_right (p.a+1) (Nat.succ_le_of_lt old)
  have digit := (p.tag x).isLt
  rw [Nat.succ_mul] at step
  unfold joinKey
  omega

theorem join_eq (p : Palette α) (key : α → Nat) (x y : α) :
    joinKey p key x = joinKey p key y ↔ key x=key y ∧ p.tag x=p.tag y := by
  constructor
  · intro eq
    have one : ¬key x<key y := by
      intro lt
      have cmp := join_small p key lt
      unfold joinKey at eq
      change key x*(p.a+1)+(p.tag x).val < key y*(p.a+1) at cmp
      omega
    have two : ¬key y<key x := by
      intro lt
      have cmp := join_small p key lt
      unfold joinKey at eq
      change key y*(p.a+1)+(p.tag y).val < key x*(p.a+1) at cmp
      omega
    have same : key x=key y := by omega
    refine ⟨same, Fin.ext ?_⟩
    unfold joinKey at eq
    rw [same] at eq
    omega
  · rintro ⟨eq,tag⟩
    simp only [joinKey,eq,tag]

private theorem refine_pairs (p : Palette α) (key : α → Nat) (xs : List α) :
    (coincidences xs key).filter p.axis.hit = coincidences xs (joinKey p key) := by
  unfold coincidences
  rw [List.filter_filter]
  apply List.filter_congr
  intro xy _
  rcases xy with ⟨x,y⟩
  rcases Decidable.em (key x=key y) with e|e <;>
    rcases Decidable.em (p.tag x=p.tag y) with h|h <;>
      simp [join_eq,Palette.axis,e,h]

theorem all_faces (ps : List (Palette α)) (xs : List α) (key : α → Nat) (t : Nat)
    (inside : ∀x∈xs,key x<t) :
    Faces (ps.map Palette.axis) (coincidences xs key) (xs.length^2) t := by
  induction ps generalizing key t with
  | nil => exact PaletteCollisionBins.collisions xs key t inside
  | cons p ps ih =>
    refine ⟨ih key t inside, ?_⟩
    rw [refine_pairs]
    exact ih (joinKey p key) (t*(p.a+1)) (fun x hx => join_small p key (inside x hx))

theorem pair_test (ps : List (Palette α)) (xs : List α) :
    xs.length^2*factors (ps.map Palette.axis) ≤
      supports (ps.map Palette.axis)*score (ps.map Palette.axis) (allPairs xs) := by
  have h := all_faces ps xs (fun _ => 0) 1 (fun _ _ => by decide)
  have bound := lower _ _ _ _ h
  have keep (rows : List (α×α)) : rows.filter (fun _ => true) = rows := by
    induction rows with
    | nil => rfl
    | cons z zs ih => simp [List.filter,ih]
  simpa only [coincidences,decide_true,keep,Nat.one_mul] using bound

end Erdos41.PalettePairFaces
#print axioms Erdos41.PalettePairFaces.join_eq
#print axioms Erdos41.PalettePairFaces.all_faces
#print axioms Erdos41.PalettePairFaces.pair_test

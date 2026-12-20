import TreeRequests
import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Positive independent sets on every finite lexicographic power of the natural numbers. -/

namespace OrdinalRay.FinitePowers

open Ordinal SimpleGraph

def board : ℕ → Type
  | 0 => ℕ
  | n+1 => ℕ × board n

def shape : ℕ → RankTree
  | 0 => .leaf
  | n+1 => .node (fun _ => shape n)

def pack : (n : ℕ) → (shape n).Point ≃ board n
  | 0 => Equiv.refl _
  | n+1 =>
    { toFun := fun x => (x.1, pack n x.2)
      invFun := fun x => ⟨x.1, (pack n).symm x.2⟩
      left_inv := by
        rintro ⟨i,x⟩
        exact congrArg (fun y : (shape n).Point => @Sigma.mk ℕ (fun _ => (shape n).Point) i y)
          ((pack n).symm_apply_apply x)
      right_inv := by
        rintro ⟨i,x⟩
        change (i, pack n ((pack n).symm x)) = _
        rw [Equiv.apply_symm_apply] }

def large : (n : ℕ) → Set (board n) → Prop
  | 0, S => S.Infinite
  | n+1, S => {j : ℕ | large n {x : board n | (j,x) ∈ S}}.Infinite

theorem positive_pack (n : ℕ) (S : Set (board n)) :
    (shape n).Positive (pack n ⁻¹' S) ↔ large n S := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    change {i : ℕ | (shape n).Positive
      (pack n ⁻¹' {x : board n | (i,x) ∈ S})}.Infinite ↔ _
    have eq : {i : ℕ | (shape n).Positive (pack n ⁻¹' {x : board n | (i,x) ∈ S})} =
        {i : ℕ | large n {x : board n | (i,x) ∈ S}} := by
      ext i
      exact ih _
    exact (congrArg Set.Infinite eq).to_iff

/-- An independent set meeting the iterated infinite-fiber predicate. -/
theorem independent_large (n : ℕ) (G : SimpleGraph (board n)) (hr : ¬ HasRay G) :
    ∃ S : Set (board n), G.IsIndepSet S ∧ large n S := by
  let root : RankTree.Task (board n) := ⟨shape n, (pack n).toEmbedding, []⟩
  obtain ⟨S, independent, big⟩ :=
    (RankTree.Task.requests (board n)).independent_positive G hr root (shape n).positive_univ
  exact ⟨S, independent, (positive_pack n S).mp big⟩

def order : (n : ℕ) → board n → board n → Prop
  | 0 => fun a b : ℕ => a < b
  | n+1 => Prod.Lex (fun a b : ℕ => a < b) (order n)

instance boardWellOrder (n : ℕ) : IsWellOrder (board n) (order n) := by
  induction n with
  | zero => exact inferInstanceAs (IsWellOrder ℕ (· < ·))
  | succ n ih =>
    let : IsWellOrder (board n) (order n) := ih
    exact inferInstanceAs (IsWellOrder (ℕ × board n) (Prod.Lex (fun a b : ℕ => a < b) (order n)))

theorem order_type (n : ℕ) : Ordinal.type (order n) = ω ^ (n+1) := by
  induction n with
  | zero =>
    change Ordinal.type (fun a b : ℕ => a < b) = ω ^ (1 : ℕ)
    rw [pow_one, Ordinal.type_nat_lt]
  | succ n ih =>
    change Ordinal.type (Prod.Lex (fun a b : ℕ => a < b) (order n)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_nat_lt, ih, pow_succ _ (n+1)]

theorem full_copy (n : ℕ) (S : Set (board n)) (big : large n S) :
    ∃ e : order n ↪r order n, ∀ x, e x ∈ S := by
  classical
  induction n with
  | zero =>
    change (S : Set ℕ).Infinite at big
    let f := Nat.nth (fun i : ℕ => i ∈ S)
    have h : StrictMono f := Nat.nth_strictMono big
    exact ⟨⟨⟨f, h.injective⟩, h.lt_iff_lt⟩, fun i => Nat.nth_mem_of_infinite big i⟩
  | succ n ih =>
    let col := Nat.nth (fun i : ℕ => large n {x : board n | (i,x) ∈ S})
    have cm : StrictMono col := Nat.nth_strictMono big
    have rich (i : ℕ) : large n {x : board n | (col i,x) ∈ S} :=
      Nat.nth_mem_of_infinite big i
    choose row inside using fun i : ℕ => ih {x : board n | (col i,x) ∈ S} (rich i)
    let f (p : ℕ × board n) := (col p.1, row p.1 p.2)
    have inj : Function.Injective f := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have ij : i = j := cm.injective (congrArg Prod.fst eq)
      subst j
      exact Prod.ext rfl ((row i).injective (congrArg Prod.snd eq))
    let e : order (n+1) ↪r order (n+1) :=
      { toEmbedding := ⟨f,inj⟩
        map_rel_iff' := by
          rintro ⟨i,x⟩ ⟨j,y⟩
          change Prod.Lex _ (order n) (f (i,x)) (f (j,y)) ↔
            Prod.Lex _ (order n) (i,x) (j,y)
          simp only [Prod.lex_def]
          change (col i < col j ∨ col i = col j ∧ order n (row i x) (row j y)) ↔
            (i < j ∨ i = j ∧ order n x y)
          constructor
          · rintro (lt | ⟨eq, rel⟩)
            · exact Or.inl (cm.lt_iff_lt.mp lt)
            · obtain rfl := cm.injective eq
              exact Or.inr ⟨rfl, (row i).map_rel_iff.mp rel⟩
          · rintro (lt | ⟨rfl,rel⟩)
            · exact Or.inl (cm lt)
            · exact Or.inr ⟨rfl, (row i).map_rel_iff.mpr rel⟩ }
    exact ⟨e, fun p => inside p.1 p.2⟩

end OrdinalRay.FinitePowers

#print axioms OrdinalRay.FinitePowers.positive_pack
#print axioms OrdinalRay.FinitePowers.independent_large
#print axioms OrdinalRay.FinitePowers.order_type
#print axioms OrdinalRay.FinitePowers.full_copy

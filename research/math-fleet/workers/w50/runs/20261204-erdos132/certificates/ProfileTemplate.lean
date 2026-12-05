module
public import ProfileRules
public section
namespace Erdos132.Coverage.ProfileTemplate
open Erdos132.Coverage Erdos132.Coverage.ProfileGraph Erdos132.Coverage.ProfileRules
open Erdos132.Coverage.Catalogue

/-- Three bits per inherited edge carry an optional concrete colour. -/
@[expose] def oldColour (old : Nat) (a b : Fin 6) : Option (Fin 4) :=
  let z := (old >>> (3 * edgePos 6 a.val b.val)) % 8
  if z = 0 then none else some ⟨(z-1)%4, Nat.mod_lt _ (by decide)⟩

@[expose] def Matches (old parent : Nat) : Prop :=
  ∀ a b (c : Fin 4), a.val < b.val → oldColour old a b = some c → packed 6 parent a b = c

instance (old parent : Nat) : Decidable (Matches old parent) := by
  unfold Matches
  infer_instance

@[expose] def graph {t : Nat} (ht : 0<t) (old : Nat)
    (rows : Fin t → Partial) (cross : Fin t → Fin t → Fin 4)
    (i j : Fin (6+t)) : Option (Fin 4) :=
  let a := min i.val j.val
  let b := max i.val j.val
  let fixed (x : Nat) : Fin 6 := ⟨x%6,Nat.mod_lt _ (by decide)⟩
  let fresh (x : Nat) : Fin t := ⟨(x-6)%t,Nat.mod_lt _ ht⟩
  if b<6 then oldColour old (fixed a) (fixed b)
  else if a<6 then rows (fresh b) (fixed a)
  else some (cross (fresh a) (fresh b))

theorem substitute {t old parent : Nat} (ht : 0<t) (agrees : Matches old parent)
    (rows : Fin t → Partial) (cross : Fin t → Fin t → Fin 4) (i j : Fin (6+t))
    (ne : i ≠ j) (c : Fin 4) (h : graph ht old rows cross i j = some c) :
    ProfileGraph.graph ht parent some rows cross i j = some c := by
  unfold graph at h
  unfold ProfileGraph.graph
  dsimp only at h ⊢
  by_cases hb : max i.val j.val < 6
  · simp only [if_pos hb] at h ⊢
    apply congrArg some
    apply agrees _ _ _ ?_ h
    have hn : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    have hs : min i.val j.val < max i.val j.val := by omega
    change min i.val j.val % 6 < max i.val j.val % 6
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hs hb),Nat.mod_eq_of_lt hb]
    exact hs
  · simpa only [if_neg hb] using h

@[expose] def ValidShape {t : Nat} (ht : 0<t) (old m small w : Nat)
    (rows : Fin t → Partial) (cross : Fin t → Fin t → Fin 4) : Prop :=
  let f : Fin m → Fin (6+t) := site (by omega) w
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, colour w i = colour w j → i = j) ∧
  ∀ i j : Fin m, i ≠ j → graph ht old rows cross (f i) (f j) =
    some (colour w (packed m small (lower i j) (upper i j)))

instance {t : Nat} (ht : 0<t) (old m small w : Nat)
    (rows : Fin t → Partial) (cross : Fin t → Fin t → Fin 4) :
    Decidable (ValidShape ht old m small w rows cross) := by
  unfold ValidShape
  infer_instance

/-- A verified geometric word can serve every parent sharing its inherited
edge colours, independently of colours on all other old edges. -/
theorem reuse {t old m parent small w : Nat} {ht : 0<t}
    {rows : Fin t → Partial} {cross : Fin t → Fin t → Fin 4}
    (h : ValidShape ht old m small w rows cross) (matchOld : Matches old parent) :
    PartialValid ht m parent small w rows cross :=
  ⟨h.1,h.2.1,fun i j ne => substitute ht matchOld rows cross _ _
    (fun eq => ne (h.1 i j eq)) _ (h.2.2 i j ne)⟩

end Erdos132.Coverage.ProfileTemplate
#print axioms Erdos132.Coverage.ProfileTemplate.substitute
#print axioms Erdos132.Coverage.ProfileTemplate.reuse

module
public import CoverageCore
public import CoverageRows
public import ProfileMask
public section
namespace Erdos132.Coverage.ProfileGraph
open Erdos132.Coverage
open Erdos132.Coverage.ProfileMask

abbrev Partial := Fin 6 → Option (Fin 4)

@[expose] def known (req : Nat) (i : Fin 6) : Option (Fin 4) :=
  let v := (req >>> (3*i.val)) % 8
  if v = 0 then none else some ⟨(v-1)%4, Nat.mod_lt _ (by decide)⟩

@[expose] def features (req : Nat) : List Feature :=
  (List.finRange 6).filterMap fun i => (known req i).map (fun c => ⟨i,c⟩)

theorem extends_of_hit {n req i : Nat} {p : Nat → Nat}
    (hit : (support n (column p n) (features req)).testBit i = true)
    (a : Fin 6) (c : Fin 4) (h : known req a = some c) : digit (p i) a.val = c := by
  have mem : (⟨a,c⟩ : Feature) ∈ features req := by
    apply List.mem_filterMap.mpr
    exact ⟨a,by simp,by simp [h]⟩
  exact support_sound (features req) hit ⟨a,c⟩ mem

/-- Complete and optional graphs of a six-site parent and its added sites
share the same indexing. -/
@[expose] def graph {α : Type} {t : Nat} (ht : 0<t) (parent : Nat)
    (old : Fin 4 → α) (row : Fin t → Fin 6 → α) (cross : Fin t → Fin t → Fin 4)
    (i j : Fin (6+t)) : α :=
  let a := min i.val j.val
  let b := max i.val j.val
  let fixed (x : Nat) : Fin 6 := ⟨x%6,Nat.mod_lt _ (by decide)⟩
  let fresh (x : Nat) : Fin t := ⟨(x-6)%t,Nat.mod_lt _ ht⟩
  if b<6 then old (packed 6 parent (fixed a) (fixed b))
  else if a<6 then row (fresh b) (fixed a)
  else old (cross (fresh a) (fresh b))

theorem agrees {t : Nat} (ht : 0<t) (parent : Nat) (observed : Fin t → Partial)
    (actual : Fin t → Fin 6 → Fin 4) (cross : Fin t → Fin t → Fin 4)
    (ext : ∀ v a c, observed v a = some c → actual v a = c)
    (i j : Fin (6+t)) (c : Fin 4) :
    graph ht parent some observed cross i j = some c → graph ht parent id actual cross i j = c := by
  unfold graph
  dsimp only
  split
  · simp
  · split
    · exact ext _ _ c
    · simp

@[expose] def PartialValid {t : Nat} (ht : 0<t) (m parent small w : Nat)
    (p : Fin t → Partial) (cross : Fin t → Fin t → Fin 4) : Prop :=
  let f : Fin m → Fin (6+t) := site (by omega) w
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, colour w i = colour w j → i = j) ∧
  ∀ i j : Fin m, i ≠ j → graph ht parent some p cross (f i) (f j) =
    some (colour w (packed m small (lower i j) (upper i j)))

instance {t : Nat} (ht : 0<t) (m parent small w : Nat) (p : Fin t → Partial)
    (cross : Fin t → Fin t → Fin 4) : Decidable (PartialValid ht m parent small w p cross) := by
  unfold PartialValid
  infer_instance

@[expose] def FullValid {t : Nat} (ht : 0<t) (m parent small w : Nat)
    (p : Fin t → Fin 6 → Fin 4) (cross : Fin t → Fin t → Fin 4) : Prop :=
  let f : Fin m → Fin (6+t) := site (by omega) w
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, colour w i = colour w j → i = j) ∧
  ∀ i j : Fin m, i ≠ j → graph ht parent id p cross (f i) (f j) =
    colour w (packed m small (lower i j) (upper i j))

theorem fullValid {t : Nat} {ht : 0<t} {m parent small w : Nat} {p : Fin t → Partial}
    {a : Fin t → Fin 6 → Fin 4} {cross : Fin t → Fin t → Fin 4}
    (h : PartialValid ht m parent small w p cross)
    (ext : ∀ v i c, p v i = some c → a v i = c) : FullValid ht m parent small w a cross :=
  ⟨h.1,h.2.1,fun i j ne => agrees ht parent p a cross ext _ _ _ (h.2.2 i j ne)⟩

end Erdos132.Coverage.ProfileGraph
#print axioms Erdos132.Coverage.ProfileGraph.extends_of_hit
#print axioms Erdos132.Coverage.ProfileGraph.fullValid

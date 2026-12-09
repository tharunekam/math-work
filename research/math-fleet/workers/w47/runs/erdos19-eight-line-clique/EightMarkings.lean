import Init.Data.List.Perm
import Init.Data.List.Lemmas

namespace Erdos19.EightExtend

/-- Decorate one incidence bit at each point. Repeated signatures can be
decorated independently, since their points may lie on different new lines. -/
inductive Marked (bit : Nat) : List Nat → List Nat → Prop
  | nil : Marked bit [] []
  | cons {a b : Nat} {xs ys : List Nat} (value : b=a ∨ b=a+bit)
      (tail : Marked bit xs ys) : Marked bit (a::xs) (b::ys)

def markings (bit : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | a::rest =>
    let tails:=markings bit rest
    tails.map (a::·) ++ tails.map ((a+bit)::·)

theorem Marked.enumerated {bit : Nat} {xs ys : List Nat} (h : Marked bit xs ys) :
    ys ∈ markings bit xs := by
  induction h with
  | nil => simp [markings]
  | cons value _ ih =>
    rcases value with h|h
    · subst_vars
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · subst_vars
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

/-- Every concrete decoration of an arbitrary ordering is represented for a
chosen ordering of the old incidence multiset, including repeated signatures. -/
theorem Marked.reorder {bit : Nat} {xs rep ys : List Nat} (equiv : xs.Perm rep)
    (h : Marked bit xs ys) : ∃ zs, Marked bit rep zs ∧ ys.Perm zs := by
  induction equiv generalizing ys with
  | nil =>
    cases h
    exact ⟨[],.nil,.nil⟩
  | cons a _ ih =>
    cases h with
    | cons value rest =>
      obtain ⟨tail,marked,eq⟩:=ih rest
      exact ⟨_,.cons value marked,.cons _ eq⟩
  | swap a b tail =>
    cases h with
    | cons one rest =>
      cases rest with
      | cons two remaining => exact ⟨_,.cons two (.cons one remaining),.swap ..⟩
  | trans _ _ left right =>
    obtain ⟨mid,hm,pm⟩:=left h
    obtain ⟨last,hl,pl⟩:=right hm
    exact ⟨last,hl,pm.trans pl⟩

def promote (value bit : Nat) (on : Bool) := if on then value+bit else value

theorem observed {α : Type*} (pts : List α) (signature : α → Nat) (bit : Nat) (on : α → Bool) :
    Marked bit (pts.map signature) (pts.map fun x => promote (signature x) bit (on x)) := by
  induction pts with
  | nil => exact .nil
  | cons x xs ih =>
    apply Marked.cons _ ih
    cases h : on x <;> simp [promote,h]

/-- The eighth line is marked after the seventh; either can share an outside
point or a previously nonempty point with the other. The proof uses no
distinctness assumption on incidence signatures. -/
theorem two_line_extension_coverage {α : Type*} (points : List α)
    (signature : α → Nat) (seventh eighth : α → Bool)
    (base : List Nat) (known : (points.map signature).Perm base) :
    ∃ middle ∈ markings 64 base, ∃ last ∈ markings 128 middle,
      (points.map fun x => promote (promote (signature x) 64 (seventh x)) 128 (eighth x)).Perm last := by
  let seven:=fun x => promote (signature x) 64 (seventh x)
  obtain ⟨middle,marked,equivalent⟩ := Marked.reorder known (observed points signature 64 seventh)
  obtain ⟨last,marked',result⟩ := Marked.reorder equivalent (observed points seven 128 eighth)
  exact ⟨middle,marked.enumerated,last,marked'.enumerated,result⟩

#print axioms two_line_extension_coverage
end Erdos19.EightExtend

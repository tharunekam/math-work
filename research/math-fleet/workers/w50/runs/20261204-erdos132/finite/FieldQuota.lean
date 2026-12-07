module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Count
public import Init.Data.List.Nat.Range
public import Init.Data.List.Find
public import Init.Data.Bool
public import Init.Omega
public import Init.RCases
public section

namespace Erdos132.FieldQuota

abbrev Pair := Nat × Nat

structure RadiusClass where
  stars : List Nat
  forbidden : List Pair

structure Root where
  size : Nat
  word : Nat
  groups : List RadiusClass
  palette : List Int
  anchor : Nat × Nat × Nat

@[expose] def digit (word i : Nat) : Nat := (word / 8^i) % 8

@[expose] def count (word size colour : Nat) : Nat :=
  ((List.range size).filter fun i => digit word i == colour).length

@[expose] def choices : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => choices (n+1) xs ++ (choices n xs).map (x::·)

theorem choices_of_sublist {xs ys : List Nat} (h : xs.Sublist ys) :
    xs ∈ choices xs.length ys := by
  induction h with
  | slnil => simp [choices]
  | @cons xs ys a h ih =>
    cases xs with
    | nil => simp [choices]
    | cons x ts =>
      change x::ts ∈ choices (ts.length+1) ys ++ _
      exact List.mem_append_left _ ih
  | cons_cons a h ih =>
    change _ ∈ _ ++ (choices _ _).map (a::·)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

@[expose] def observed (r : Root) (words : List Nat) (c : Nat) : Nat :=
  count r.word (r.size*(r.size-1)/2) c + (words.map fun w => count w r.size c).foldl (·+·) 0

@[expose] def admissible (r : Root) (stars : List Nat) : Bool :=
  let t := 11-r.size
  decide (observed r stars 4 ≤ 7 ∧
    ((List.range 4).map fun c => 12-observed r stars c).foldl (·+·) 0 ≤ t*(t-1)/2)

@[expose] def hasPair (p : Pair) (words : List Nat) : Bool := words.contains p.1 && words.contains p.2

@[expose] def covered (r : Root) (g : RadiusClass) : Bool :=
  (choices (11-r.size) g.stars).all fun ws =>
    !admissible r ws || g.forbidden.any (fun p => hasPair p ws)

theorem hit {r : Root} {g : RadiusClass} (safe : covered r g=true)
    {ws : List Nat} (subset : ws.Sublist g.stars) (size : ws.length=11-r.size)
    (quota : admissible r ws=true) : ∃ p∈g.forbidden, p.1∈ws ∧ p.2∈ws := by
  have mem := choices_of_sublist subset
  rw [size] at mem
  have check : (!admissible r ws || g.forbidden.any (fun p => hasPair p ws)) = true :=
    List.all_eq_true.mp safe ws mem
  rw [quota] at check
  change g.forbidden.any (fun p => hasPair p ws)=true at check
  obtain ⟨p,hp,kept⟩ := List.any_eq_true.mp check
  exact ⟨p,hp,by simpa [hasPair] using kept⟩

@[expose] def edge (r : Root) (i j : Nat) : Int :=
  if i=j then 0 else
    let a := min i j
    let b := max i j
    r.palette.getD (digit r.word (a*(2*r.size-a-1)/2+(b-a-1))) 0

@[expose] def spoke (r : Root) (w i : Nat) : Int := r.palette.getD (digit w i) 0

@[expose] def longer (r : Root) (p : Pair) : Bool :=
  let (a,b,c) := r.anchor
  let A := edge r a b
  let C := edge r a c
  let T := A+C-edge r b c
  let G := 4*A*C-T*T
  let U := fun w => A+spoke r w a-spoke r w b
  let V := fun w => C+spoke r w a-spoke r w c
  let du := U p.1-U p.2
  let dv := V p.1-V p.2
  decide (0 < G ∧ 9*G < C*du*du-T*du*dv+A*dv*dv)

@[expose] def Root.check (r : Root) : Bool :=
  r.groups.all fun g => covered r g && g.forbidden.all (longer r)

theorem longer_hit {r : Root} (verified : r.check=true) {g : RadiusClass} (member : g∈r.groups)
    {ws : List Nat} (subset : ws.Sublist g.stars) (size : ws.length=11-r.size)
    (quota : admissible r ws=true) :
    ∃ p∈g.forbidden, p.1∈ws ∧ p.2∈ws ∧ longer r p=true := by
  obtain ⟨good,high⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified g member)
  obtain ⟨p,h,hl,hr⟩ := hit good subset size quota
  exact ⟨p,h,hl,hr,List.all_eq_true.mp high p h⟩

end Erdos132.FieldQuota
#print axioms Erdos132.FieldQuota.choices_of_sublist
#print axioms Erdos132.FieldQuota.longer_hit

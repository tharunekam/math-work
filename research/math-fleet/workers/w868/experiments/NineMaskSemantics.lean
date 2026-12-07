module
prelude
public import W868Draft.CountedCoverLeaves
public import W868Draft.SevenCatalogueStep

@[expose] public section
namespace W868.NineMasks

open W868.CoverSearch W868.PositiveCover

abbrev Vertex := Fin 9
abbrev Mask := Fin 512

def support (s : Mask) : List Vertex := (List.finRange 9).filter (fun v => s.val.testBit v.val)
def cost (s : Mask) : Nat := (support s).length
def paint (c : Nat) (v : Vertex) : Fin 4 := ⟨(c >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def blocks (s : Mask) (c : Nat) : Bool :=
  decide (∀ k : Fin 4, (support s).any (fun v => decide (paint c v = k)) = true)

theorem blocks_iff (s : Mask) (c : Nat) :
    blocks s c = true ↔ ∀ k : Fin 4, ∃ v ∈ support s, paint c v = k := by
  simp only [blocks,decide_eq_true_eq,List.any_eq_true]

def Proper (E c : Nat) : Prop :=
  ∀ i j : Vertex, W868.SevenFamily.bits E i j = true → paint c i ≠ paint c j

instance (E c : Nat) : Decidable (Proper E c) := by unfold Proper; infer_instance

def Legal (E : Nat) (s : Mask) : Prop :=
  ∀ a ∈ support s, ∀ b ∈ support s, ∀ c ∈ support s,
    W868.SevenFamily.bits E a b = true → W868.SevenFamily.bits E a c = true →
      W868.SevenFamily.bits E b c = true → False

def edgeCount (E : Nat) : Nat := ((List.finRange 36).filter (fun i => E.testBit i.val)).length

def Result (E budget : Nat) : Prop :=
  ∀ xs : List Mask, (∀ s ∈ xs, Legal E s) → (xs.map cost).sum ≤ budget →
    ∃ c : Nat, Proper E c ∧ ∀ s ∈ xs, blocks s c = false

private theorem spare_three : ∀ a b c : Fin 4, ∃ k : Fin 4, a ≠ k ∧ b ≠ k ∧ c ≠ k := by decide

private theorem short_list (xs : List Vertex) (small : xs.length < 4) (f : Vertex → Fin 4) :
    ∃ k : Fin 4, ∀ v ∈ xs, f v ≠ k := by
  cases xs with
  | nil => exact ⟨0,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a xs =>
    cases xs with
    | nil =>
      obtain ⟨k,h,_,_⟩ := spare_three (f a) (f a) (f a)
      refine ⟨k,?_⟩
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      subst v
      exact h
    | cons b xs =>
      cases xs with
      | nil =>
        obtain ⟨k,ha,hb,_⟩ := spare_three (f a) (f b) (f b)
        refine ⟨k,?_⟩
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · exact ha
        · exact hb
      | cons c xs =>
        cases xs with
        | nil =>
          obtain ⟨k,ha,hb,hc⟩ := spare_three (f a) (f b) (f c)
          refine ⟨k,?_⟩
          intro v hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
        | cons d rest =>
          simp only [List.length_cons] at small
          omega

theorem blocking_cost (s : Mask) (c : Nat) (hit : blocks s c = true) : 4 ≤ cost s := by
  apply Classical.byContradiction
  intro small
  obtain ⟨k,avoids⟩ := short_list (support s) (by unfold cost at small; omega) (paint c)
  obtain ⟨v,inside,eq⟩ := (blocks_iff s c).mp hit k
  exact avoids v inside eq

abbrev Triple := Vertex × Vertex × Vertex

def triMask (t : Triple) : Nat := (2^t.1.val ||| 2^t.2.1.val) ||| 2^t.2.2.val

def Triangle (E : Nat) (t : Triple) : Prop :=
  W868.SevenFamily.bits E t.1 t.2.1 = true ∧
  W868.SevenFamily.bits E t.1 t.2.2 = true ∧
  W868.SevenFamily.bits E t.2.1 t.2.2 = true

instance (E : Nat) (t : Triple) : Decidable (Triangle E t) := by unfold Triangle; infer_instance

def fastLegal (triangles : List Triple) (s : Mask) : Bool :=
  triangles.all (fun t => decide (s.val &&& triMask t ≠ triMask t))

abbrev Attachment (triangles : List Triple) := {s : Mask // fastLegal triangles s = true}

theorem support_member (s : Mask) (v : Vertex) : v ∈ support s ↔ s.val.testBit v.val = true := by
  simp [support]

private theorem tri_inside (s : Mask) (t : Triple) (inside : s.val &&& triMask t = triMask t) :
    t.1 ∈ support s ∧ t.2.1 ∈ support s ∧ t.2.2 ∈ support s := by
  have bit (v : Vertex) (yes : (triMask t).testBit v.val = true) : v ∈ support s := by
    apply (support_member s v).mpr
    have h := congrArg (fun n : Nat => n.testBit v.val) inside
    simpa [Nat.testBit_and,yes] using h
  refine ⟨bit _ ?_,bit _ ?_,bit _ ?_⟩ <;>
    simp [triMask,Nat.testBit_or,Nat.testBit_two_pow]

theorem legal_fast {E : Nat} {triangles : List Triple} (valid : ∀ t ∈ triangles, Triangle E t)
    (s : Mask) (legal : Legal E s) : fastLegal triangles s = true := by
  apply List.all_eq_true.mpr
  intro t ht
  apply decide_eq_true
  intro subset
  obtain ⟨a,b,c⟩ := tri_inside s t subset
  obtain ⟨ab,ac,bc⟩ := valid t ht
  exact legal _ a _ b _ c ab ac bc

def Pool (E : Nat) (previous : List Mask) (c : Nat) : Prop :=
  Proper E c ∧ ∀ s ∈ previous, blocks s c = false

def Task (E : Nat) (triangles : List Triple) (previous : List Mask) (budget m : Nat) : Prop :=
  CountSafe (fun s : Attachment triangles => cost s.val)
    (fun s c => blocks s.val c = true) (Pool E previous) budget m

theorem zero_count {E : Nat} {triangles : List Triple} {previous : List Mask} {budget : Nat}
    (c : Nat) (valid : Pool E previous c) : Task E triangles previous budget 0 := by
  intro xs size _ _
  have eq : xs = [] := List.length_eq_zero_iff.mp size
  subst xs
  exact ⟨c,valid,fun _ h => False.elim (List.not_mem_nil h)⟩

theorem finish {E budget : Nat} (triangles : List Triple)
    (valid : ∀ t ∈ triangles, Triangle E t)
    (cases : ∀ m, 4*m ≤ budget → Task E triangles [] budget m) : Result E budget := by
  have all := safe_of_counts
    (cost := fun s : Attachment triangles => cost s.val)
    (blocks := fun s c => blocks s.val c = true) (pool := Pool E [])
    (fun s c _ hit => blocking_cost s.val c hit) cases
  intro xs allowed fits
  have lift (ys : List Mask) (okay : ∀ s ∈ ys, Legal E s) :
      ∃ zs : List (Attachment triangles), zs.map (fun a => a.val) = ys := by
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons s ys ih =>
      obtain ⟨zs,eq⟩ := ih (fun a ha => okay a (List.mem_cons_of_mem _ ha))
      exact ⟨⟨s,legal_fast valid s (okay s List.mem_cons_self)⟩ :: zs,congrArg (List.cons s) eq⟩
  obtain ⟨zs,eq⟩ := lift xs allowed
  have charge : (zs.map (fun a => cost a.val)).sum = (xs.map cost).sum := by
    rw [←eq,List.map_map]
    rfl
  obtain ⟨c,hc,avoid⟩ := all zs (by rw [charge]; exact fits)
  refine ⟨c,hc.1,?_⟩
  intro s hs
  rw [←eq] at hs
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hs
  cases h : blocks a.val c with
  | false => rfl
  | true => exact False.elim (avoid a mem h)

end W868.NineMasks

#print axioms W868.NineMasks.blocks_iff
#print axioms W868.NineMasks.blocking_cost
#print axioms W868.NineMasks.legal_fast
#print axioms W868.NineMasks.finish

import Mathlib
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Source: CoverSearchSound.lean

namespace W868.CoverSearch

universe u v

/-- The indicated pool contains a colouring that survives every allowed
list of attachments within the edge budget. -/
def SafePool {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget : Nat) : Prop :=
  ∀ xs : List A, (xs.map cost).sum ≤ budget → ∃ c, pool c ∧ ∀ s ∈ xs, ¬blocks s c

/-- A node chooses a proper colouring still compatible with all previously
accounted-for attachments. Every attachment that blocks this colouring
leads to a cheaper remaining instance. A dominating replacement may
remove additional colourings while charging a smaller cost. -/
theorem pivot {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (replace : A → A)
    (price : ∀ s, blocks s c → cost s ≤ budget → cost (replace s) ≤ cost s)
    (stronger : ∀ s, blocks s c → cost s ≤ budget → ∀ t, blocks s t → blocks (replace s) t)
    (branches : ∀ s, blocks s c → cost s ≤ budget →
      SafePool cost blocks (fun t => pool t ∧ ¬blocks (replace s) t) (budget-cost (replace s))) :
    SafePool cost blocks pool budget := by
  intro xs fits
  by_cases clean : ∀ s ∈ xs, ¬blocks s c
  · exact ⟨c,member,clean⟩
  · obtain ⟨s,proof⟩ := Classical.not_forall.mp clean
    have inside : s ∈ xs := Classical.byContradiction (fun no => proof (fun h => False.elim (no h)))
    have hit : blocks s c := Classical.byContradiction (fun no => proof (fun _ => no))
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits
    have affordable : cost s ≤ budget := by omega
    have cheaper := price s hit affordable
    have left : ((pre++post).map cost).sum ≤ budget - cost (replace s) := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool,miss⟩,other⟩ := branches s hit affordable (pre++post) left
    refine ⟨d,inPool,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with before | tail
    · exact other t (List.mem_append_left _ before)
    · rcases List.mem_cons.mp tail with eq | after
      · exact fun h => miss (stronger s hit affordable d (by simpa only [eq] using h))
      · exact other t (List.mem_append_right _ after)

/-- If every attachment that blocks the chosen colouring already exceeds
the residual edge budget, the node closes immediately. -/
theorem terminal {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (expensive : ∀ s, blocks s c → budget < cost s) : SafePool cost blocks pool budget := by
  apply pivot c member id
  · exact fun _ _ _ => Nat.le_refl _
  · exact fun _ _ _ _ h => h
  · intro s hit low
    exact False.elim ((Nat.not_lt_of_ge low) (expensive s hit))

end W868.CoverSearch


-- Source: CountedCoverSearch.lean

namespace W868.CoverSearch

universe u v

/-- The attachment count is fixed, and only attachments costing at least
four are retained. The pool describes the proper colourings still available. -/
def CountSafe {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget m : Nat) : Prop :=
  ∀ xs : List A, xs.length = m → (∀ s ∈ xs, 4 ≤ cost s) → (xs.map cost).sum ≤ budget →
    ∃ c, pool c ∧ ∀ s ∈ xs, ¬ blocks s c

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem remove_cheap {A : Type v} {C : Type u} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} (xs : List A)
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s) :
    ∃ ys : List A, (ys.map cost).sum ≤ (xs.map cost).sum ∧ (∀ s ∈ ys, 4 ≤ cost s) ∧
      ∀ c, pool c → (∀ s ∈ ys, ¬blocks s c) → ∀ s ∈ xs, ¬blocks s c := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ h => False.elim (List.not_mem_nil h),fun _ _ h => h⟩
  | cons s xs ih =>
    obtain ⟨ys,fits,floor,restore⟩ := ih
    by_cases large : 4 ≤ cost s
    · refine ⟨s :: ys,?_,?_,?_⟩
      · exact Nat.add_le_add_left fits (cost s)
      · intro a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact large
        · exact floor a tail
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact clear _ List.mem_cons_self
        · exact restore c hc (fun t ht => clear t (List.mem_cons_of_mem _ ht)) a tail
    · refine ⟨ys,?_,floor,?_⟩
      · simp only [List.map_cons,List.sum_cons]
        omega
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact fun hit => large (price _ c hc hit)
        · exact restore c hc clear a tail

theorem safe_of_counts {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget : Nat}
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s)
    (checked : ∀ m, 4*m ≤ budget → CountSafe cost blocks pool budget m) :
    SafePool cost blocks pool budget := by
  intro xs fits
  obtain ⟨ys,cheaper,floor,restore⟩ := remove_cheap xs price
  have small := Nat.le_trans cheaper fits
  obtain ⟨c,inPool,clear⟩ := checked ys.length (Nat.le_trans (floor_sum ys floor) small) ys rfl floor small
  exact ⟨c,inPool,restore c inPool clear⟩

theorem counted_pivot {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget m : Nat}
    (c : C) (inPool : pool c)
    (checked : ∀ s, blocks s c → 4 ≤ cost s → cost s + 4*m ≤ budget →
      CountSafe cost blocks (fun d => pool d ∧ ¬blocks s d) (budget-cost s) m) :
    CountSafe cost blocks pool budget (m+1) := by
  intro xs size floor fits
  by_cases clear : ∀ s ∈ xs, ¬ blocks s c
  · exact ⟨c,inPool,clear⟩
  · obtain ⟨s,fails⟩ := Classical.not_forall.mp clear
    have member : s ∈ xs := Classical.byContradiction (fun no => fails (fun h => False.elim (no h)))
    have blocked : blocks s c := Classical.byContradiction (fun no => fails (fun _ => no))
    have large := floor s member
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
    have kept : ∀ a ∈ pre ++ post, 4 ≤ cost a := by
      intro a alive
      rcases List.mem_append.mp alive with front | back
      · exact floor _ (List.mem_append_left _ front)
      · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ back))
    have length : (pre ++ post).length = m := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    have rest := floor_sum (pre ++ post) kept
    rw [length] at rest
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits rest
    have available : cost s + 4*m ≤ budget := by omega
    have smaller : ((pre ++ post).map cost).sum ≤ budget - cost s := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool',miss⟩,other⟩ := checked s blocked large available (pre++post) length kept smaller
    refine ⟨d,inPool',?_⟩
    intro a ha
    rcases List.mem_append.mp ha with front | tail
    · exact other _ (List.mem_append_left _ front)
    · rcases List.mem_cons.mp tail with rfl | back
      · exact miss
      · exact other _ (List.mem_append_right _ back)

end W868.CoverSearch


-- Source: WeightedCoverCore.lean

namespace W868.PositiveCover

universe u v

def mass {C : Type u} : List (C × Nat) → Nat
  | [] => 0
  | (_,w) :: rest => w + mass rest

def charge {C : Type u} {A : Type v} (blocks : A → C → Bool) (s : A) :
    List (C × Nat) → Nat
  | [] => 0
  | (c,w) :: rest => (if blocks s c then w else 0) + charge blocks s rest

def load {C : Type u} {A : Type v} (blocks : A → C → Bool) : List A → List (C × Nat) → Nat
  | [], _ => 0
  | s :: xs, colors => charge blocks s colors + load blocks xs colors

private theorem separate {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (c : C) (w : Nat) (colors : List (C × Nat)) :
    load blocks xs ((c,w)::colors) = load blocks xs [(c,w)] + load blocks xs colors := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [load,charge,ih]
    omega

private theorem hit_once {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {xs : List A} {c : C} (w : Nat) {s : A} (inside : s ∈ xs) (hits : blocks s c = true) :
    w ≤ load blocks xs [(c,w)] := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil inside)
  | cons a xs ih =>
    rcases List.mem_cons.mp inside with rfl | tail
    · simp only [load,charge,hits,ite_true,Nat.add_zero]
      omega
    · have smaller := ih tail
      simp only [load]
      omega

private theorem hit_every {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (colors : List (C × Nat))
    (hit : ∀ p ∈ colors, ∃ s ∈ xs, blocks s p.1 = true) :
    mass colors ≤ load blocks xs colors := by
  induction colors with
  | nil => exact Nat.zero_le _
  | cons p colors ih =>
    obtain ⟨s,mem,yes⟩ := hit p List.mem_cons_self
    have left := hit_once p.2 mem yes
    have right := ih (fun q hq => hit q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨c,w⟩
    change w ≤ load blocks xs [(c,w)] at left
    rw [separate]
    change w + mass colors ≤ _
    omega

private theorem price_sum {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (cost : A → Nat) (xs : List A) (colors : List (C × Nat)) (scale offset : Int)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset) :
    (load blocks xs colors : Int) ≤ scale * ((xs.map cost).sum : Int) + offset * (xs.length : Int) := by
  induction xs with
  | nil => simp [load]
  | cons a xs ih =>
    have head := price a List.mem_cons_self
    have tail := ih (fun s hs => price s (List.mem_cons_of_mem _ hs))
    simp only [load,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ,
      Int.mul_add,Int.mul_one]
    omega

/-- The certificate gives nonnegative integer weights as natural numbers.
A signed offset charges each attachment, and the total charge is bounded
using the exact attachment count. -/
theorem weighted_list {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {cost : A → Nat} {pool : C → Prop} (xs : List A) (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (budget : Nat)
    (scaleNonneg : 0 ≤ scale) (fits : (xs.map cost).sum ≤ budget)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int)) :
    ∃ c, pool c ∧ ∀ s ∈ xs, blocks s c = false := by
  apply Classical.byContradiction
  intro missing
  have hit (p : C × Nat) (inside : p ∈ colors) : ∃ s ∈ xs, blocks s p.1 = true := by
    apply Classical.byContradiction
    intro nobody
    apply missing
    refine ⟨p.1,valid p inside,?_⟩
    intro s mem
    cases yes : blocks s p.1 with
    | false => rfl
    | true => exact False.elim (nobody ⟨s,mem,yes⟩)
  have lower := hit_every blocks xs colors hit
  have upper := price_sum blocks cost xs colors scale offset price
  have castFits : ((xs.map cost).sum : Int) ≤ (budget : Int) := by omega
  have monotone := Int.mul_le_mul_of_nonneg_left castFits scaleNonneg
  omega

end W868.PositiveCover


-- Source: CountedCoverLeaves.lean

namespace W868.PositiveCover

open W868.CoverSearch

universe u v

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem member_budget {A : Type v} {cost : A → Nat} {m budget : Nat}
    (xs : List A) (size : xs.length = m) (floor : ∀ a ∈ xs, 4 ≤ cost a)
    (fits : (xs.map cost).sum ≤ budget) {s : A} (inside : s ∈ xs) :
    cost s + 4*(m-1) ≤ budget := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
  have rest := floor_sum (cost:=cost) (pre++post) (by
    intro a h
    rcases List.mem_append.mp h with earlier | later
    · exact floor _ (List.mem_append_left _ earlier)
    · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
  simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons] at rest size fits
  omega

theorem constant_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (c : C) (valid : pool c)
    (clear : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget → blocks s c = false) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  refine ⟨c,valid,?_⟩
  intro s inside hit
  have empty := clear s (floor s inside) (member_budget xs size floor fits inside)
  exact Bool.false_ne_true (empty.symm.trans hit)

/-- A weight leaf with a signed per-attachment offset. All terms checked by
a concrete certificate are integer expressions and Boolean lookups. -/
theorem weighted_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (scaleNonneg : 0 ≤ scale)
    (prices : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget →
      (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < (mass colors : Int)) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  have exactExcess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int) := by
    rw [size]
    exact excess
  obtain ⟨c,belongs,clear⟩ := weighted_list xs colors valid scale offset budget scaleNonneg fits
    (fun s inside => prices s (floor s inside) (member_budget xs size floor fits inside)) exactExcess
  exact ⟨c,belongs,fun s inside h => Bool.false_ne_true ((clear s inside).symm.trans h)⟩

end W868.PositiveCover


-- Source: SevenFamilyCert.lean


namespace W868.SevenFamily

abbrev V := Fin 7
abbrev Colour := Fin 4
abbrev Subset := Fin 128

def contains (s : Subset) (v : V) : Prop := s.val.testBit v.val = true

def pairIndex (i j : Nat) : Nat :=
  let b := max i j
  b * (b - 1) / 2 + min i j

def adjacent (E : Nat) (i j : V) : Bool := i != j && E.testBit (pairIndex i j)

def paint (codes : Array Nat) (k v : V) : Colour :=
  ⟨(codes[k.val]?.getD 0 >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def slot (w o : Nat) : V :=
  ⟨((w >>> o) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def missing (w : Nat) (i : V) : Colour :=
  ⟨(w >>> (7 + 2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩

def Proper (E : Nat) (codes : Array Nat) : Prop :=
  ∀ k i j : V, adjacent E i j = true → paint codes k i ≠ paint codes k j

def RowOK (E : Nat) (codes : Array Nat) (s : Subset) (w : Nat) : Prop :=
  if w.testBit 0 then
    contains s (slot w 1) ∧ contains s (slot w 4) ∧ contains s (slot w 7) ∧
    adjacent E (slot w 1) (slot w 4) = true ∧ adjacent E (slot w 1) (slot w 7) = true ∧
    adjacent E (slot w 4) (slot w 7) = true
  else
    ∀ k : V, k ≠ slot w 1 → k ≠ slot w 4 →
      ∀ v : V, contains s v → paint codes k v ≠ missing w k

instance (s : Subset) (v : V) : Decidable (contains s v) := by
  unfold contains
  infer_instance

instance (E : Nat) (c : Array Nat) : Decidable (Proper E c) := by
  unfold Proper
  infer_instance

instance (E : Nat) (c : Array Nat) (s : Subset) (w : Nat) : Decidable (RowOK E c s w) := by
  unfold RowOK
  split <;> infer_instance

def TriangleFreeOn (R : V → V → Prop) (s : Subset) : Prop :=
  ∀ i j k : V, contains s i → contains s j → contains s k → R i j → R i k → R j k → False

def HasFamily (R : V → V → Prop) : Prop :=
  ∃ f : V → V → Colour, (∀ k i j : V, R i j → f k i ≠ f k j) ∧
    ∀ s : Subset, TriangleFreeOn R s → ∃ a b : V, ∀ k : V, k ≠ a → k ≠ b →
      ∃ t : Colour, ∀ v : V, contains s v → f k v ≠ t

theorem checked_family (E : Nat) (codes rows : Array Nat) (proper : Proper E codes)
    (checked : ∀ s : Subset, RowOK E codes s (rows[s.val]?.getD 0)) :
    HasFamily (fun i j => adjacent E i j = true) := by
  refine ⟨paint codes,proper,?_⟩
  intro s free
  let w := rows[s.val]?.getD 0
  have row : RowOK E codes s w := checked s
  unfold RowOK at row
  split at row
  · obtain ⟨x,y,z,xy,xz,yz⟩ := row
    exact False.elim (free _ _ _ x y z xy xz yz)
  · exact ⟨slot w 1,slot w 4,fun k h k' => ⟨missing w k,row k h k'⟩⟩

end W868.SevenFamily


-- Source: SevenCatalogueStep.lean

namespace W868.SevenFamily

abbrev Relation (n : Nat) := Fin n → Fin n → Bool

def bits {n : Nat} (E : Nat) (x y : Fin n) : Bool :=
  x != y && E.testBit (pairIndex x.val y.val)

def extension (n E m : Nat) (x y : Fin (n+1)) : Bool :=
  if x.val = n then
    if y.val = n then false else m.testBit y.val
  else
    if y.val = n then m.testBit x.val else bits E x y

def Represents {n : Nat} (A B : Relation n) : Prop :=
  ∃ p : Fin n → Fin n, (∀ x, ∃ y, p y = x) ∧ ∀ i j, B (p i) (p j) = A i j

theorem rep_trans {n : Nat} {A B C : Relation n} (ab : Represents A B) (bc : Represents B C) :
    Represents A C := by
  obtain ⟨p,ps,ph⟩ := ab
  obtain ⟨q,qs,qh⟩ := bc
  refine ⟨q ∘ p, ?_, fun i j => (qh (p i) (p j)).trans (ph i j)⟩
  intro x
  obtain ⟨y,rfl⟩ := qs x
  obtain ⟨z,rfl⟩ := ps y
  exact ⟨z,rfl⟩

theorem pack_bits {n : Nat} (f : Fin n → Bool) :
    ∃ m : Fin (2^n), ∀ i : Fin n, m.val.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,correct⟩ := ih (fun i => f i.succ)
    let b : Nat := if f 0 then 1 else 0
    have small : b < 2^1 := by cases h : f 0 <;> simp [b,h]
    have val : b.testBit 0 = f 0 := by cases h : f 0 <;> simp [b,h]
    have size : 2^1 * m.val + b < 2^(n+1) := by
      have hm := m.isLt
      rw [Nat.pow_succ]
      omega
    refine ⟨⟨2^1 * m.val + b,size⟩,?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      change (2^1*m.val+b).testBit 0 = f 0
      rw [Nat.testBit_two_pow_mul_add _ small]
      exact val
    | succ i =>
      change (2^1*m.val+b).testBit (i.val+1) = f i.succ
      rw [Nat.testBit_two_pow_mul_add _ small]
      simpa using correct i

def Covers (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ∃ k : Fin count, Represents (bits (table k)) R

theorem initial : Covers 0 1 (fun _ => 0) := by
  intro R _ _
  exact ⟨0,id,fun x => ⟨x,rfl⟩,fun i => Fin.elim0 i⟩

theorem advance {n c d : Nat} {old : Fin c → Nat} {next : Fin d → Nat}
    (prev : Covers n c old)
    (steps : ∀ k (m : Fin (2^n)), ∃ h : Fin d,
      Represents (bits (next h)) (extension n (old k) m.val)) :
    Covers (n+1) d next := by
  intro R diag sym
  obtain ⟨k,p,onto,ph⟩ := prev (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc)
  obtain ⟨m,code⟩ := pack_bits (fun i => R ((p i).castSucc) (Fin.last n))
  obtain ⟨h,ref⟩ := steps k m
  refine ⟨h,rep_trans ref ?_⟩
  let q : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  refine ⟨q,?_,?_⟩
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨Fin.last n,by simp [q]⟩
    | cast i =>
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j.castSucc,by simp [q]⟩
  · intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension] using diag (Fin.last n)
      | cast j => simpa [q,extension,Nat.ne_of_lt j.isLt] using (sym (Fin.last n) ((p j).castSucc)).trans (code j).symm
    | cast i =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension,Nat.ne_of_lt i.isLt] using (code i).symm
      | cast j =>
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [q,extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using ph i j

def permAt (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((w >>> (3*i.val)) % 8) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def StepOK (n old m new p inv : Nat) : Prop :=
  (∀ x : Fin (n+1), permAt n p (permAt n inv x) = x) ∧
  (∀ i j : Fin (n+1), extension n old m (permAt n p i) (permAt n p j) = bits new i j)

instance (n old m new p inv : Nat) : Decidable (StepOK n old m new p inv) := by
  unfold StepOK
  infer_instance

theorem checked_step {n old m new p inv : Nat} (ok : StepOK n old m new p inv) :
    Represents (bits new) (extension n old m) :=
  ⟨permAt n p,fun x => ⟨permAt n inv x,ok.1 x⟩,ok.2⟩

end W868.SevenFamily


-- Source: NineMaskSemantics.lean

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


-- Source: NineMaskPivot.lean

namespace W868.NineMasks

open W868.CoverSearch

theorem pivot {E budget m : Nat} {triangles : List Triple} {previous : List Mask}
    (c : Nat) (valid : Pool E previous c)
    (children : ∀ s : Attachment triangles, blocks s.val c = true → 4 ≤ cost s.val →
      cost s.val + 4*m ≤ budget →
      Task E triangles (s.val :: previous) (budget-cost s.val) m) :
    Task E triangles previous budget (m+1) := by
  apply counted_pivot c valid
  intro s hit floor bound xs size large fits
  obtain ⟨d,⟨proper,avoids⟩,clear⟩ := children s hit floor bound xs size large fits
  refine ⟨d,⟨⟨proper,fun a ha => avoids a (List.mem_cons_of_mem _ ha)⟩,?_⟩,clear⟩
  intro bad
  have missing := avoids s.val List.mem_cons_self
  exact Bool.false_ne_true (missing.symm.trans bad)

end W868.NineMasks

#print axioms W868.NineMasks.pivot

-- Source: NineMaskConstantPilot.lean

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace W868.NineMasks.ConstantPilot
open W868.NineMasks W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,5,6),(0,5,7),(0,5,8),(1,4,6),(1,4,7),(1,4,8),(1,5,6),(1,5,7),(1,5,8),(2,3,6),(2,3,7),(2,3,8),(2,5,6),(2,5,7),(2,5,8),(3,4,6),(3,4,7),(3,4,8)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 17045626528 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper259648 : Proper 17045626528 259648 := by decide

private theorem node1 : Task 17045626528 triangles [] 4 0 := by
  apply zero_count 259648
  refine ⟨proper259648,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private theorem node2 : Task 17045626528 triangles [] 4 1 := by
  refine constant_leaf 259648 ?_ ?_
  ·
    refine ⟨proper259648,?_⟩
    intro s hs
    exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 4 → blocks s 259648 = false := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

theorem checked : Result 17045626528 (28-edgeCount 17045626528) := by
  have count : edgeCount 17045626528 = 24 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | k+2 => omega

end W868.NineMasks.ConstantPilot

#print axioms W868.NineMasks.ConstantPilot.checked

-- Source: NineMaskSignedPilot.lean

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace W868.NineMasks.SignedPilot
open W868.NineMasks W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,2,7),(0,2,8),(0,6,7),(1,2,7),(1,2,8),(1,5,8),(3,4,5),(3,4,6),(3,5,8),(4,6,7)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 12799764998 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper187920 : Proper 12799764998 187920 := by decide
private theorem proper242832 : Proper 12799764998 242832 := by decide
private theorem proper256080 : Proper 12799764998 256080 := by decide
private theorem proper256272 : Proper 12799764998 256272 := by decide

private theorem node1 : Task 12799764998 triangles [] 9 0 := by
  apply zero_count 256272
  refine ⟨proper256272,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private theorem node2 : Task 12799764998 triangles [] 9 1 := by
  refine weighted_leaf [(256272,1),(256080,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper256272,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper256080,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 9 →
        (charge blocks s [(256272,1),(256080,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node3 : Task 12799764998 triangles [] 9 2 := by
  refine weighted_leaf [(256272,1),(187920,1),(256080,1),(242832,1)] ?_ 1 (-3) (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    ·
      refine ⟨proper256272,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper187920,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper256080,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper242832,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(2-1) ≤ 9 →
        (charge blocks s [(256272,1),(187920,1),(256080,1),(242832,1)] : Int) ≤ 1 * (cost s : Int) + (-3) := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

theorem checked : Result 12799764998 (28-edgeCount 12799764998) := by
  have count : edgeCount 12799764998 = 19 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | 2 => exact node3
  | k+3 => omega

end W868.NineMasks.SignedPilot

#print axioms W868.NineMasks.SignedPilot.checked

-- Source: NineMaskPivotPilot.lean

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace W868.NineMasks.PivotPilot
open W868.NineMasks W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,6,7),(0,7,8),(1,5,8),(1,7,8),(2,7,8),(3,5,6),(4,5,6),(4,5,8),(4,6,7),(4,7,8)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 49308035104 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper187524 : Proper 49308035104 187524 := by decide
private theorem proper187540 : Proper 49308035104 187540 := by decide
private theorem proper189456 : Proper 49308035104 189456 := by decide
private theorem proper227392 : Proper 49308035104 227392 := by decide
private theorem proper235536 : Proper 49308035104 235536 := by decide
private theorem proper242052 : Proper 49308035104 242052 := by decide
private theorem proper242068 : Proper 49308035104 242068 := by decide
private theorem proper243776 : Proper 49308035104 243776 := by decide
private theorem proper243780 : Proper 49308035104 243780 := by decide

private theorem node1 : Task 49308035104 triangles [] 9 0 := by
  apply zero_count 227392
  refine ⟨proper227392,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private theorem node2 : Task 49308035104 triangles [] 9 1 := by
  refine weighted_leaf [(187524,1),(242068,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper242068,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 9 →
        (charge blocks s [(187524,1),(242068,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node4 : Task 49308035104 triangles [226] 5 1 := by
  refine weighted_leaf [(243780,1),(187524,1),(187540,1)] ?_ 0 2 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    ·
      refine ⟨proper243780,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(243780,1),(187524,1),(187540,1)] : Int) ≤ 0 * (cost s : Int) + 2 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node5 : Task 49308035104 triangles [228] 5 1 := by
  refine weighted_leaf [(189456,1),(235536,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper189456,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper235536,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(189456,1),(235536,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node6 : Task 49308035104 triangles [297] 5 1 := by
  refine weighted_leaf [(187524,1),(242068,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper242068,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(187524,1),(242068,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node7 : Task 49308035104 triangles [300] 5 1 := by
  refine weighted_leaf [(189456,1),(187540,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper189456,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(189456,1),(187540,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node8 : Task 49308035104 triangles [230] 4 1 := by
  refine weighted_leaf [(243776,1),(187540,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper243776,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 4 →
        (charge blocks s [(243776,1),(187540,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node9 : Task 49308035104 triangles [301] 4 1 := by
  refine weighted_leaf [(187524,1),(242052,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper242052,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 4 →
        (charge blocks s [(187524,1),(242052,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node3 : Task 49308035104 triangles [] 9 2 := by
  refine pivot 227392 ?_ ?_
  ·
    refine ⟨proper227392,?_⟩
    intro s hs
    exact False.elim (List.not_mem_nil hs)
  · intro s hit floor bound
    have choices : ∀ s : Mask, fastLegal triangles s = true →
        blocks s 227392 = true → 4 ≤ cost s → cost s + 4*1 ≤ 9 →
        s.val = 226 ∨ s.val = 228 ∨ s.val = 297 ∨ s.val = 300 ∨ s.val = 230 ∨ s.val = 301 := by decide
    have chosen := choices s.val s.property hit floor bound
    rcases chosen with h | h | h | h | h | h
    · have eq : s.val = (226 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node4
    · have eq : s.val = (228 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node5
    · have eq : s.val = (297 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node6
    · have eq : s.val = (300 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node7
    · have eq : s.val = (230 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node8
    · have eq : s.val = (301 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node9

theorem checked : Result 49308035104 (28-edgeCount 49308035104) := by
  have count : edgeCount 49308035104 = 19 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | 2 => exact node3
  | k+3 => omega

end W868.NineMasks.PivotPilot

#print axioms W868.NineMasks.PivotPilot.checked
